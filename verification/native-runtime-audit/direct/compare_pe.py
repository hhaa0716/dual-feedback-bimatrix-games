"""Compare two Windows Lean-generated DLLs after excluding linker timestamp fields."""
import argparse
import hashlib
import json
from pathlib import Path
import struct


def digest(data):
    return hashlib.sha256(data).hexdigest()


def layout(data):
    u16=lambda i:struct.unpack_from("<H",data,i)[0]
    u32=lambda i:struct.unpack_from("<I",data,i)[0]
    pe=u32(60)
    if data[:2]!=b"MZ" or data[pe:pe+4]!=b"PE\0\0" or u16(pe+24)!=0x20b:
        raise ValueError("expected a 64-bit PE image")
    opt=pe+24
    sect=opt+u16(pe+20)
    sections=[]
    for i in range(u16(pe+6)):
        size,rva,raw,offset=struct.unpack_from("<4I",data,sect+40*i+8)
        sections.append((rva,min(size,raw),offset))
    # Optional header data directory 6 is the IMAGE_DEBUG_DIRECTORY list.
    debug=u32(opt+112+6*8)
    table_size=u32(opt+116+6*8)
    if not debug or not table_size or table_size%28:
        raise ValueError("invalid PE debug directory")
    debug_offset=next(offset+debug-rva for rva,size,offset in sections
                      if rva<=debug and debug+table_size<=rva+size)
    stamps=[pe+8]+[debug_offset+28*i+4 for i in range(table_size//28)]
    result=bytearray(data)
    for addr in stamps:
        result[addr:addr+4]=bytes(4)
    return stamps,bytes(result)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("original",type=Path)
    p.add_argument("rebuilt",type=Path)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    orig=a.original.read_bytes();built=a.rebuilt.read_bytes()
    so,ao=layout(orig);sb,ab=layout(built)
    if so!=sb or ao!=ab:
        raise ValueError("DLL differences extend beyond the linker timestamps")
    report={"complete":True,"file_size":len(orig),"original_sha256":digest(orig),
            "rebuilt_sha256":digest(built),"normalized_sha256":digest(ao),
            "coff_and_debug_timestamp_offsets":so,
            "different_bytes":[i for i in range(len(orig)) if orig[i]!=built[i]]}
    a.out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
