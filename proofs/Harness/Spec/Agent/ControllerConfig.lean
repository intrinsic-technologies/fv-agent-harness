import Harness.Spec.Controller.Edition
import Harness.Spec.Channel.Harness.Transcript
import Harness.Spec.Channel.Provider.Response
import Harness.Spec.Channel.DirectPrivacy
import Harness.Spec.Channel.Provider.Request

set_option autoImplicit false

namespace JobChannel.Controller

open _root_.JobChannel.Harness

def tools :=
    (literal "[{\"type\":\"function\",\"name\":\"list_dir\",\"d" ++
     literal "escription\":\"List a directory (names; a " ++
     literal "trailing / marks a directory).\",\"paramet" ++
     literal "ers\":{\"type\":\"object\",\"properties\":{\"pat" ++
     literal "h\":{\"type\":\"string\"}},\"required\":[\"path\"" ++
     literal "],\"additionalProperties\":false},\"strict\"" ++
     literal ":true},{\"type\":\"function\",\"name\":\"read_f" ++
     literal "ile\",\"description\":\"Read a text file.\",\"" ++
     literal "parameters\":{\"type\":\"object\",\"properties\":" ++
     literal "{\"path\":{\"type\":\"string\"}},\"required\":" ++
     literal "[\"path\"],\"additionalProperties\":false},\"" ++
     literal "strict\":true},{\"type\":\"function\",\"name\":" ++
     literal "\"write_file\",\"description\":\"Create or ov" ++
     literal "erwrite a text file with the given conte" ++
     literal "nt.\",\"parameters\":{\"type\":\"object\",\"prop" ++
     literal "erties\":{\"path\":{\"type\":\"string\"},\"conte" ++
     literal "nt\":{\"type\":\"string\"}},\"required\":[\"path" ++
     literal "\",\"content\"],\"additionalProperties\":fals" ++
     literal "e},\"strict\":true},{\"type\":\"function\",\"na" ++
     literal "me\":\"stat\",\"description\":\"File metadata:" ++
     literal " type, mode, owner uid, size.\",\"paramete" ++
     literal "rs\":{\"type\":\"object\",\"properties\":{\"path" ++
     literal "\":{\"type\":\"string\"}},\"required\":[\"path\"]" ++
     literal ",\"additionalProperties\":false},\"strict\":" ++
     literal "true},{\"type\":\"function\",\"name\":\"chmod\"," ++
     literal "\"description\":\"Change a file's permissio" ++
     literal "n bits (octal string, e.g. \\\"644\\\").\",\"p" ++
     literal "arameters\":{\"type\":\"object\",\"properties\"" ++
     literal ":{\"path\":{\"type\":\"string\"},\"mode\":{\"type" ++
     literal "\":\"string\"}},\"required\":[\"path\",\"mode\"]," ++
     literal "\"additionalProperties\":false},\"strict\":t" ++
     literal "rue},{\"type\":\"function\",\"name\":\"rename\"," ++
     literal "\"description\":\"Move or rename a file.\",\"" ++
     literal "parameters\":{\"type\":\"object\",\"properties" ++
     literal "\":{\"from\":{\"type\":\"string\"},\"to\":{\"type\"" ++
     literal ":\"string\"}},\"required\":[\"from\",\"to\"],\"ad" ++
     literal "ditionalProperties\":false},\"strict\":true" ++
     literal "},{\"type\":\"function\",\"name\":\"run\",\"descr" ++
     literal "iption\":\"Compile and run a C file with /" ++
     literal "work/bin/tinycc in a fresh child. Return" ++
     literal "s output, diagnostics and exit status.\"," ++
     literal "\"parameters\":{\"type\":\"object\",\"propertie" ++
     literal "s\":{\"path\":{\"type\":\"string\"}},\"required\"" ++
     literal ":[\"path\"],\"additionalProperties\":false}," ++
     literal "\"strict\":true}]")

def instructions :=
    (literal "You are a coding agent working in /work." ++
     literal " Your tools have no network access. Use " ++
     literal "write_file for C source and pass the sou" ++
     literal "rce path to run. Each run starts TinyCC " ++
     literal "in a fresh guest process, compiles the f" ++
     literal "ile to native x86-64 code and executes i" ++
     literal "t. Use one file with int main(void), int" ++
     literal "eger arithmetic and arrays. Include <std" ++
     literal "io.h> for printf or puts. External libra" ++
     literal "ries are unavailable. Check the exit sta" ++
     literal "tus and output. Fix any errors and try a" ++
     literal "gain. Report only observed results.")

def owner (ed : Edition) : Harness.Config :=
  ⟨task ed, instructions, literal "gpt-6.2-sol", literal "low", tools⟩

def tool (name help : String) (args : List String) : Provider.Value :=
  .obj [(literal "type",.str (literal "function")),
    (literal "name",.str (literal name)),(literal "description",.str (literal help)),
    (literal "parameters",.obj [
      (literal "type",.str (literal "object")),
      (literal "properties",.obj (args.map fun a =>
        (literal a,.obj [(literal "type",.str (literal "string"))]))),
      (literal "required",.arr (args.map fun a => .str (literal a))),
      (literal "additionalProperties",.flag false)]),
    (literal "strict",.flag true)]

def schema : Provider.Value := .arr [
  tool "list_dir" "List a directory (names; a trailing / marks a directory)." ["path"],
  tool "read_file" "Read a text file." ["path"],
  tool "write_file" "Create or overwrite a text file with the given content." ["path","content"],
  tool "stat" "File metadata: type, mode, owner uid, size." ["path"],
  tool "chmod" "Change a file's permission bits (octal string, e.g. \"644\")." ["path","mode"],
  tool "rename" "Move or rename a file." ["from","to"],
  tool "run" "Compile and run a C file with /work/bin/tinycc in a fresh child. Returns output, diagnostics and exit status." ["path"]]

end JobChannel.Controller
