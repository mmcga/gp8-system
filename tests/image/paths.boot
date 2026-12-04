+--------------------------------+
|/> mkdir /abcdefghijkl          |
|/> mkdir /abcdefghijklm         |
|bad name                        |
|/> mkdir /abcdefghijkl/abcdefghi|
|/> mkdir /abcdefghijkl/abcdefghi|
|/> touch /abcdefghijkl/abcdefghi|
|bad name                        |
|/>                              |
+--------------------------------+
state=EXECUTE/WAIT PC=3E70 A=03 B=84 SEL=A DEPTH=2 instructions=1189611
waiting for input (INP) and no more input queued
exit 3
