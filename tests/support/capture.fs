\ What a word prints, as text: Gforth 1.0's >string-execute, and the same for a host that lacks
\ it but has a deferred TYPE and EMIT (Gforth 0.7.3). Test-only.
\ Example: : shown ( n -- c-addr u ) ['] . >string-execute ;  5 shown is the text "5 ".
[undefined] >string-execute [if]
4096 constant caught-room
create caught caught-room allot  variable caught#  variable caught-file
\ Text for another file (OUTFILE-EXECUTE's) goes there.
: catch-type ( c-addr u -- )
  outfile-id caught-file @ <> if outfile-id write-file throw exit then
  dup caught# @ + caught-room > abort" capture.fs: the printed text is too long"
  tuck caught caught# @ + swap move caught# +! ;
: catch-emit ( c -- ) here c! here 1 catch-type ;
\ Run xt; the text it printed, valid until the next call. TYPE and EMIT are put back, a THROW passes.
: >string-execute ( i*x xt -- j*x c-addr u )
  0 caught# !  outfile-id caught-file !  action-of type action-of emit 2>r
  ['] catch-type is type ['] catch-emit is emit
  catch 2r> is emit is type throw caught caught# @ ;
[then]
