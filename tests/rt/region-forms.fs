\ Two readings of one module file compared, for region.fs and region-both-ways.fs: every cell
\ of the two buffers the same, or an address in the one and the same place in the other; the
\ two object maps the same. (Not the bytes after a cut file's last whole cell: what is behind
\ the file in its last cell is as the memory was.) Test-only; the words of src/rt/region.fs are in the search order.
: same-cell? ( x1 x2 delta -- flag ) >r 2dup = -rot swap - r> = or ;
: buffers-differ ( rd1 rd2 -- n ) {: a b :} 0  b rd-buffer @ a rd-buffer @ - {: delta :}
  a rd-size @ -8 and 0 ?do a rd-buffer @ i + @ b rd-buffer @ i + @ delta same-cell? 1+ +
  cell +loop ;
: maps-same? ( rd1 rd2 -- flag ) {: a b :} a own view-bits @ a rd-size @ map-bytes
  b own view-bits @ over compare 0= ;
