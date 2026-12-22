import Harness.Proofs.ServiceDecodeDocStack
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

def Parent.close (f : Parent) (r : Kid) (j : Nat) : Node :=
  let kids := f.kids ++ [r]
  ⟨⟨f.index,f.kind,f.key,f.start,j,r.next,none,containerValue f.kind kids⟩,kids⟩

def Atom.Output.node (o : Atom.Output) (n i j : Nat) (key : Bytes) : Node :=
  ⟨⟨i,o.kind,key,j,n-o.rest.length,i+1,o.string,o.value⟩,[]⟩

abbrev Plan := Option (Archive × Nat)
abbrev Resume := Archive → Nat → List Parent → Bytes → Plan

def ascend (again : Resume) (i : Nat) : List Parent → Archive → Kid → Bytes → Plan
  | [], book, _, xs => if ws xs = [] then some (book,i+1) else none
  | f::fs, book, r, xs =>
    match ws xs with
    | [] => none
    | b::tail =>
      if b = 44 ∧ i < 65536 then
        again book (i+1) ({f with kids := f.kids ++ [r]}::fs) tail
      else if b = Close.delimiter f.kind then
        let node := f.close r (skip r.stop xs+1)
        ascend again i fs (book.record node) node.toKid tail
      else none

def install (again : Resume) (book : Archive) (i n j : Nat) (fs : List Parent)
    (key : Bytes) (o : Atom.Output) : Plan :=
  if o.descend then
    if fs.length+1 < 64 ∧ i < 65536 then
      again book (i+1) (⟨i,o.kind,key,j,[]⟩::fs) o.rest
    else none
  else
    let node := o.node n i j key
    ascend again i fs (book.record node) node.toKid o.rest

def loop (n : Nat) : Nat → Resume
  | 0 => fun _ _ _ _ => none
  | fuel+1 => fun book i fs xs =>
    match nextKey n xs fs with
    | none => none
    | some (key,tail) =>
      match Atom.parse n tail with
      | none => none
      | some o => install (loop n fuel) book i n (n-tail.length) fs key o

def emptyBook : Archive := fun _ => ⟨⟨0,0,[],0,0,0,none,.null⟩,[]⟩

def plan (raw : Bytes) : Plan := loop raw.length 65536 emptyBook 1 [] raw

structure PostedChild (s t : X86.State σ) (raw : Bytes) (book : Archive)
    (i : Nat) (fs : List Parent) (r : Kid) (xs : Bytes) : Prop where
  closed : Close.Closed s t raw.length i r.stop fs.length xs
  pos : Position raw r.stop xs
  wait : Waiting s raw t.external book r.index r.start r.key fs
  forest : Forest t.external raw book r.index r.next r.stop
  row : (book r.index).toKid = r
  link : field32 t.external (cell r.index 4) r.next
  leaf : Leaf raw r.start r.stop r.value (64-fs.length)
  lt : r.start < r.stop
  step : r.index < r.next
  next : r.next = i+1

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
