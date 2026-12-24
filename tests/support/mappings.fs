\ For tests of what happens when Linux refuses one more memory mapping: used-up ( room -- )
\ makes mappings until this process has only room of them left (vm.max_map_count, which is
\ read, never changed), by guard pages in one block that is reserved and hardly touched.
: lines ( fid -- n )
  0 begin over pad 4096 rot read-file throw ?dup while
    pad swap bounds ?do i c@ 10 = - loop repeat nip ;
: mappings ( -- n )
  s" /proc/self/maps" r/o open-file throw dup lines swap close-file throw ;
: mappings-most ( -- n )
  s" /proc/sys/vm/max_map_count" r/o open-file throw >r
  pad 80 r@ read-line throw drop  r> close-file throw  pad swap evaluate ;
: used-up ( room -- )
  mappings-most mappings - swap - dup 1+ pagesize * alloc-mmap throw swap
  dup 1 and >r  2/ 0 ?do dup guardpage pagesize 2* + loop
  r> if pagesize + guardpage else drop then ;   \ (at the block's end: one mapping more)
