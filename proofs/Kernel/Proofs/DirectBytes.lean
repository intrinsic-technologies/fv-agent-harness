import Kernel.Proofs.ByteControl
import Kernel.Proofs.ByteMoves
import Kernel.Proofs.BusMemoryWords

noncomputable section

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def fixedRO (a : Addr) : Prop :=
  inRO a ∧ ¬ configurable (a.toNat - 0x1ff000)

def fixedAt (a : Addr) : UInt8 := pinnedByte (a.toNat - 0x1ff000)

theorem atPhysical_fixed [NetworkConfig] {a : Addr} (ha : fixedRO a) :
    atPhysical a = fixedAt a := by
  rw [atPhysical, equiv_reader, ofFile_fixed _ ha.2, fixedAt]

theorem CodeImage.byte {m : Ram} (h : CodeImage m) {a : Addr} (ha : Inside fixedRO a 1) :
    memLoad m a 8 = (fixedAt a).toBitVec := by
  obtain ⟨cfg,im⟩ := h
  letI := cfg
  have addr := ha.2.2 a (by omega) (by omega)
  have val : BusMemory.ValueAt m a (fixedAt a).toBitVec := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    have hp := im a (.inr addr.1)
    rw [atPhysical_fixed addr] at hp
    simpa [storedByte] using hp
  exact val.ram rfl

namespace Form

def rom8 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := (read8 r am).bytes
  book := (read8 r am).book
  guard x := Inside fixedRO (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let v := (fixedAt (x.ea am k)).toBitVec
    ⟨x.pc+BitVec.ofNat 64 k,x.put (gprNumber 0 0 r) (v.setWidth 64),x.flags,.none⟩

theorem rom8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (rom8 r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside fixedRO (am.addrAt s k) 1 := ea.symm ▸
    (show Inside fixedRO ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have val := h.code.byte guard
  have len : (rom8 r am).bytes.length = k := by simp [rom8,read8,k]; omega
  have safe : DataReadable s (am.addrAt s k) 1 := by
    refine ⟨guard.1,guard.2.1,fun i hi => ?_⟩
    change (peek s.external.ram _).isSome
    exact h.present _ (Inputs.rom (guard.byte i hi).1)
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) safe
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,val,ea]; rfl
end Form

macro "byte_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,$facts,*]))

end Kernel.Proofs.Direct
