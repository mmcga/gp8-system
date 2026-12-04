+--------------------------------+
|/> cat /a                       |
|                                |
|corrupted file                  |
|/> cp /a /b                     |
|corrupted file                  |
|/> hello                        |
|corrupted file                  |
|/>                              |
+--------------------------------+
state=EXECUTE/WAIT PC=3FA4 A=03 B=84 SEL=A DEPTH=2 instructions=615976
waiting for input (INP) and no more input queued
exit 3
