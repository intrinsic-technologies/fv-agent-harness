import Harness.Proofs.ServiceDecodeDocPost
import Harness.Proofs.ServiceDecodeDocForest
import Harness.Proofs.ServiceDecodeFamilyBase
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

structure Keep (s : X86.State σ) (i j d : Nat) (P : Nat → Prop) : Prop where
  off : ∀ k, Protected 0 i j k → ¬ P k
  slots : ∀ a, a < d → a < 64 → ∀ k, SpanAt (nest s a) 4 k → ¬ P k

structure KeepKey (s : X86.State σ) (i j d : Nat) (P : Nat → Prop) : Prop
    extends Keep s i j d P where
  key : ∀ k, SpanAt (cell i 8) 4 k → ¬ P k

structure Parent where
  index : Nat
  kind : Nat
  key : Bytes
  start : Nat
  kids : List Kid

structure Shell (s : X86.State σ) (raw : Bytes) (m : σ) (book : Archive) (i j d : Nat)
    (f : Parent) : Prop where
  low : 0 < f.index
  lt : f.index < i
  kind : f.kind = 1 ∨ f.kind = 2
  data : DataAt m f.index f.start f.start f.kind none
  top : field32 m (nest s d) f.index
  kids : Kids m book f.kind (f.index+1) i j f.kids
  forest : Forest m raw book (f.index+1) i j

def Waiting (s : X86.State σ) (raw : Bytes) (m : σ) (book : Archive)
    (i j : Nat) (key : Bytes) : List Parent → Prop
  | [] => i = 1 ∧ key = [] ∧ ws (raw.take j) = []
  | f :: fs =>
    Shell s raw m book i j fs.length f ∧
    Before raw f.kind f.start f.kids key j (64-(fs.length+1)) ∧
    (f.kind = 1 → Name m j i key) ∧ Waiting s raw m book f.index f.start f.key fs

def Pending (s : X86.State σ) (raw : Bytes) (m : σ) (book : Archive)
    (i j : Nat) : List Parent → Prop
  | [] => i = 1 ∧ j = 0
  | f :: fs => Shell s raw m book i j fs.length f ∧
    Family raw f.kind f.start f.kids j (64-(fs.length+1)) ∧
    Waiting s raw m book f.index f.start f.key fs

def nextKey (n : Nat) (xs : Bytes) : List Parent → Option (Bytes × Bytes)
  | [] => some ([],ws xs)
  | f :: _ => if f.kind = 1 then Member.parse n (f.kids.map Kid.key) (ws xs)
              else some ([],ws xs)

def BeginResult (s : X86.State σ) (raw : Bytes) (book : Archive) (i : Nat) (fs : List Parent) :
    Option (Bytes × Bytes) → Prop
  | none => ∃ u, ReplyDone s u []
  | some (key,tail) =>
    Position raw (raw.length-tail.length) tail ∧ ∃ u,
      Atom.Start s u raw.length i (raw.length-tail.length) fs.length tail ∧
      Waiting s raw u.external book i (raw.length-tail.length) key fs

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
