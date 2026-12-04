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
state=EXECUTE/WAIT PC=3F62 A=03 B=84 SEL=A DEPTH=2 instructions=606914
waiting for input (INP) and no more input queued
exit 3
