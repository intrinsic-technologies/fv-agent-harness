import Harness.Proofs.Controller.RecordDone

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

variable [StackModel σ] [Separate σ]

theorem closeRecord (p : At img s 0x89c recordSP) (f : Routines img ed)
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j])) (low : (pcAt j).toNat < 0x100100000)
    (buf : Buffer s d) (arg : gpr s 7 = x) (len : dword s 6 = word32 raw.length)
    (small : raw.length < 2^32) (src : Stable s x raw) :
    ∃ t, Done img origin s t j d raw := by
  obtain ⟨a,pa,ea⟩ := at89c (p.start f.record)
  have top : stackPtr a = recordSP+8 := by
    change gpr a 4 = _
    rw [ea]; change stackPtr s + 8 = _
    rw [p.depth]
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  obtain ⟨b,pb,path,same,sp,regs,ptr,size⟩ :=
    tailJump (prepareRestore p pa top old) space f.record top
  have copy := same.trans pa.mem
  have entry := unchanged buf copy
  have input := src.move (Delta.still (hi := 0) copy)
  have avail : Available b x d.length raw.length raw := by
    intro fit
    refine ⟨input.supply.build _ fit,.inl ?_⟩
    rw [pushAddr,sp]
    rcases input.range with l | ⟨_,l⟩ <;> exact Nat.le_trans l (by decide)
  have sec : dword b 6 = word32 raw.length := by rw [dword,size,ea]; exact len
  obtain ⟨t,h⟩ := Controller.append f.append pb (Nat.lt_of_lt_of_le low pb.wide)
    entry (by rw [ptr,ea]; exact arg) sec small avail
  have delta : Delta b t (stackPtr b).toNat :=
    ⟨h.delta,fun y lo hi => h.untouched y lo (Nat.lt_of_lt_of_le hi (by rw [pushAddr,sp]; decide))⟩
  have point := pb.toPlaced.modified h.delta (by decide) h.ready (h.rip.trans pb.bank.top)
  have walk := fun dead : Compiled.incoming (pcAt j) = 0 =>
    ((CheckedTravel.path pa.encoded).join path).join (.path (h.checked (by rw [point.rip]; exact dead)))
  have last : stackPtr t = driveSP := by rw [h.sp,sp,BitVec.sub_add_cancel]
  refine ⟨t,point,walk,(Delta.still copy).then (delta.widen (by rw [sp]; decide)),last,
    regs.then h.saved,h.value.result,fun fit => ?_⟩
  have ok := h.buffer entry
  rw [after,ite_eq_left fit] at ok
  exact ok

end Writing

end JobChannel.Controller
