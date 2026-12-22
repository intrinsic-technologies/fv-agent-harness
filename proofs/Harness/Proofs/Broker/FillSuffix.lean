import Harness.Proofs.Broker.InitRoom
import Harness.Proofs.Broker.ExactCopy

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {key nonce tail : Bytes} {ctx ptr : Word} {α β γ δ : UInt8}

theorem ByteSource.drop (r : ByteSource s x raw) (ok : i ≤ raw.length) :
    ByteSource s (bump x i) (raw.drop i) := by
  have h : ByteSource s x (raw.take i ++ raw.drop i) := by rw [List.take_append_drop]; exact r
  have b := h.cut
  rw [List.length_take,Nat.min_eq_left ok] at b
  exact b

theorem fillSuffix [Separate σ] (code : initCode.found img) (p : Position img s 0xec1 n vs)
    (m : Material s ctx ptr key nonce) (above : (stackPtr s).toNat+8*vs.length ≤ ctx.toNat)
    (arg : gpr s 7 = ctx) (src : gpr s 2 = ptr) :
    ∃ t, LocalPath initCode s t ∧ Position img t 0xede n vs ∧ Keep s t [0,1] ∧
      Change s t (ctx.toNat+40) (ctx.toNat+48) ∧
      Resident t.external (bump ctx 40) (nonce.drop 4) := by
  obtain ⟨a,ha,ea⟩ := atec1 (p.site code).start
  obtain ⟨b,hb,eb⟩ := atec8 ha
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [eb,ea]; rfl
  have start : gpr b 0 = Part.initial .suffix := by rw [eb,ea]; rfl
  have fromNonce : Part.source .suffix b = bump ptr 4 := by
    have v : gpr b 2 = ptr := by rw [eb,ea]; exact src
    change gpr b 2 + (-8#64 + 12) = _
    rw [v]; rfl
  have dest : Part.target .suffix b = bump ctx 40 := by
    have v : gpr b 7 = ctx := by rw [eb,ea]; exact arg
    change gpr b 7 + (-8#64 + 48) = _
    rw [v]; rfl
  have ch : Change s b (ctx.toNat+40) (ctx.toNat+48) := .still hb.mem
  have off := m.room.off (i := 40) (by decide)
  have room := m.room.bytes.bound
  have order := m.order
  have size := m.nonceSize
  have mb := m.move ch (by omega) (by omega)
  obtain ⟨t,path,pos,keep,delta,written⟩ := exactCopy .suffix code (p.readOnly hb sp)
    start fromNonce dest (mb.nonceData.drop (by omega))
    (by rw [List.length_drop,size]; rfl) (mb.room.bytes.slice (by decide) (by omega))
    (by rw [List.length_drop,size,off,bump,BitVec.toNat_add_of_lt] <;>
        simp only [BitVec.toNat_ofNat] <;> omega) (by rw [sp,off]; omega)
  rw [off] at delta
  refine ⟨t,hb.route.join path,pos,?_,ch.then delta,written⟩
  intro j free
  have nz : j ≠ 0 := fun e => free (by rw [e]; decide)
  rw [keep j free,eb,ea]; simp only [setReg,nz,↓reduceIte]

end Binary

end JobChannel.Broker.Linked
