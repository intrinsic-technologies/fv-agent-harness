import Kernel.Proofs.PrepCopyHighGuard
import Kernel.Proofs.PrepCopyExtra
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem HighStore.allowed {m : Ram} {a : Addr} (h : HighStore m a 1) (v : BitVec 8) :
    Allowed (.store (a-0xffff800000000000) v) := by
  have lo := h.1.lo
  have hi := h.1.hi
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro p hp
    unfold Protected imm inText inRO BootPT.used at hp
    omega
  · intro p hp
    unfold Scratch at hp
    omega

theorem HighStore.frame {m r : Ram} {a : Addr} {n : Nat}
    (h : HighStore m a n) (fr : Frame (fun p => ¬ Scratch p) m r) : HighStore r a n := by
  refine ⟨h.1,?_⟩
  intro i hi
  rw [fr]
  · exact h.2 i hi
  · have := (h.1.byte hi).1
    unfold Scratch
    omega

namespace Form

theorem storeHigh8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeHigh8X rex r am) := by
  intro inst mm dm sm tick s h _ hc g
  let k := 3+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : HighStore s.external ((project s).ea am k) 1 := g
  have len : (storeHigh8X rex r am).bytes.length = k := by
    simp [storeHigh8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := h.high [rex] (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (by rw [sc]; exact .inl rfl)
    (h.encodedAt hc) (by have low := h.low hc; rw [len] at low; exact low)
    (p := (project s).ea am k - 0xffff800000000000)
    (by rw [sc]; change BusMemory.High (am.addrAt s k) _ 1; rw [ea]; exact guard.1) guard.2
  simp only [sc] at step
  refine ⟨guard.allowed _,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external] <;> rfl

theorem storeHigh8X_local (rex r am) : Local (storeHigh8X rex r am) := by
  apply local_of_mem
  intro x m fr g
  have h : HighStore x.ram (x.ea am (3+am.tail.length)) 1 := g
  exact ⟨h.frame fr,fun _ => rfl⟩

theorem dec64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 1) : Verified (Direct.Form.dec64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.dec_r64_step s h rex m hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem dec64_local (rex m) : Local (Direct.Form.dec64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem jmp8_ok (d : BitVec 8) : Verified (Direct.Form.jmp8 d) := by
  intro inst mm dm sm tick s h _ hc g
  have step := IRQ.Library.X86Proofs.jmp_rel8_step s h.armed d (h.encodedAt hc) (h.low hc)
    (h.bounded g)
  exact ⟨trivial,_,step,rfl,rfl,rfl,rfl,rfl,rfl,.same⟩

theorem jmp8_local (d) : Local (Direct.Form.jmp8 d) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Form

theorem Cert.jmp8 {w : InitialWorld} {l : Loader} {n : Nat} {Q : View → Prop}
    {x : View} {pc : Addr} {d : BitVec 8} (site : Site pc (Direct.Form.jmp8 d)) (dest : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (text : inText dest) (ip : x.pc = pc)
    (cont : Cert w l n {x with pc := dest} Q) : Cert w l (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ⟨?_,trivial,?_⟩
  · change (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact Nat.lt_trans text.2 (by decide)
  · change inText (x.pc + 2 + d.signExtend 64)
    rw [ip,hd]; exact text
  · change Cert w l n {x with pc := x.pc + 2 + d.signExtend 64} Q
    rw [ip,hd]; exact cont

macro "prep_jmp8 " site:term:max " to " target:term:max : tactic =>
  `(tactic| (refine Cert.jmp8 $site $target (by decide +kernel) (by unfold inText; decide) rfl ?_))

end Kernel.Proofs.Direct.PrepCert
