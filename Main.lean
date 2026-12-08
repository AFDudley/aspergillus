import AspergillusV2Shell

def main (args : List String) : IO UInt32 :=
  AspergillusV2Shell.Trampoline.run args
