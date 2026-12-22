import Harness.Proofs.Controller.RecordTail
import Harness.Proofs.Controller.RecordPiece

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

structure Done (img : ByteArray) (origin s t : X86.State σ) (j : Nat) (d raw : Bytes) : Prop where
  point : Placed img t j
  route : Compiled.incoming (pcAt j) = 0 → CheckedTravel s t
  delta : Delta s t driveSP.toNat
  depth : stackPtr t = driveSP
  regs : Fixed origin t
  value : gpr t 0 = success d.length raw.length
  buf : d.length + raw.length ≤ maxRequest → Buffer t (d ++ raw)

theorem Done.before (q : Done img origin t u j d raw) (path : CheckedTravel s t)
    (change : Delta s t driveSP.toNat) : Done img origin s u j d raw :=
  ⟨q.point,fun dead => path.join (q.route dead),change.then q.delta,q.depth,q.regs,q.value,q.buf⟩

theorem Done.add (q : Done img origin t u j (d ++ raw) data)
    (path : CheckedTravel s t) (change : Delta s t driveSP.toNat) :
    Done img origin s u j d (raw ++ data) := by
  refine ⟨q.point,fun dead => path.join (q.route dead),change.then q.delta,q.depth,q.regs,?_,?_⟩
  · rw [q.value,success,success,List.length_append,List.length_append,Nat.add_assoc]
  · rw [List.length_append,← List.append_assoc]
    exact fun fit => q.buf (by rw [List.length_append,Nat.add_assoc]; exact fit)

variable [StackModel σ]

theorem failed (p : At img s 0x9da recordSP) (f : Routines img ed)
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) (bad : ¬ d.length + raw.length ≤ maxRequest) :
    ∃ t, Done img origin s t j d raw := by
  obtain ⟨a,pa,ea⟩ := at9da (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at9dc pa
  have top : stackPtr b = recordSP+8 := by
    change gpr b 4 = _
    rw [eb,ea]
    change stackPtr s + 8 = _
    rw [p.depth]
  have zero : gpr b 0 = 0 := by rw [eb,ea,BitVec.xor_self]; rfl
  obtain ⟨t,ret⟩ := restoreRecord (prepareRestore p pb top old) f.record top zero low
  exact ⟨t,ret.point,fun dead => (CheckedTravel.path pb.encoded).join (ret.route dead),.still (ret.eq.trans pb.mem),ret.depth,
    ret.regs,by rw [ret.value,success,ite_eq_right bad],fun fit => (bad fit).elim⟩

end Writing

end JobChannel.Controller
