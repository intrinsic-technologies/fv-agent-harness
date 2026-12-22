import Kernel.Proofs.PrepMsrClear
import Kernel.Proofs.PrepMsrStack
import Kernel.Proofs.PrepRamGuards

namespace Kernel.Proofs.Direct.PrepMsr.Final
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def pushed (m : Ram) (len : Nat) (f : Addr) : View :=
  ⟨0x200396,(argument len).set 4 0x123fff8,f,memStore m 0x123fff8 (2#64)⟩

def target (m : Ram) (len : Nat) : View :=
  ⟨0x200397,argument len,2,memStore m 0x123fff8 (2#64)⟩

theorem argument_sp (len : Nat) : (argument len)[4] = 0x1240000 := by
  simp [argument]

theorem push_view (m : Ram) (len : Nat) (f : Addr) (q : Sample) :
    let x : View := ⟨0x200394,argument len,f,m⟩
    (pushTwo.eval x q).apply x = pushed m len f := by
  change (⟨0x200396,(argument len).set 4 ((argument len)[4]-8),f,
    memStore m ((argument len)[4]-8) (2#64)⟩ : View) = _
  rw [argument_sp]
  rfl

theorem pop_view (m : Ram) (len : Nat) (f : Addr) (q : Sample) (hf : clearStatusFlags f = 2) :
    (popFlags.eval (pushed m len f) q).apply (pushed m len f) = target m len := by
  have sp : (pushed m len f).sp = 0x123fff8 := by
    change ((argument len).set 4 0x123fff8)[4] = _
    simp
  have reset (r : Vector Addr 32) : (r.set 4 0x123fff8).set 4 r[4] = r := by simp
  have restore := reset (argument len)
  rw [argument_sp] at restore
  change (⟨0x200397,((argument len).set 4 0x123fff8).set 4 ((pushed m len f).sp+8),
    clearStatusFlags f,memStore m 0x123fff8 (2#64)⟩ : View) = _
  rw [sp,hf]
  exact congrArg (fun r => (⟨0x200397,r,2,memStore m 0x123fff8 (2#64)⟩ : View)) restore

theorem pair (w : InitialWorld) (l : Loader) (m : Ram) (len : Nat) (f : Addr)
    (bank : Backed m ⟨0x100000,0x3ff00000⟩) (hf : clearStatusFlags f = 2) :
    PrepCert.Cert w l 2 ⟨0x200394,argument len,f,m⟩ (fun y => y = target m len) := by
  have sp : (argument len)[4]-8 = 0x123fff8 := by rw [argument_sp]; decide
  refine .issue push_site rfl ?_ fun q => ⟨?_,?_,?_⟩
  · change PrepCert.Store m ((argument len)[4]-8) 8
    rw [sp]
    exact PrepRam.stack_store bank (by decide) (by decide)
  · change inText 0x200396
    unfold inText; decide
  · change PrepCert.Permit w l (.store ((argument len)[4]-8) (2#64))
    rw [sp]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  · rw [push_view]
    refine .issue pop_site rfl ?_ fun u => ⟨?_,trivial,.done (pop_view m len f u hf)⟩
    · have top : (pushed m len f).sp = 0x123fff8 := by
        change ((argument len).set 4 0x123fff8)[4] = _
        simp
      change PrepCert.Read (pushed m len f).ram (pushed m len f).sp 8 ∧
        memLoad (pushed m len f).ram (pushed m len f).sp 64 = 2 ∧ clearStatusFlags f = 2
      rw [top]
      exact ⟨PrepRam.stack_read (LoaderSpan.backed_store bank 0x123fff8 (2#64))
        (by decide) (by decide),read_back m 0x123fff8 (2#64) (by decide) (by decide),hf⟩
    · change inText 0x200397
      unfold inText; decide

theorem toCall (w : InitialWorld) (l : Loader) (x : View) (upper : Upper x.regs)
    (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (flags : clearDirectionFlag (clearStatusFlags x.flags) = 2) (df : DirectionFlagClear x.flags)
    (rsp : x.regs[4] = 0x1240000) (rdx : x.regs[2] = BitVec.ofNat 64 (bootSecretKeyLen w))
    (ip : x.pc = 0x200371) (rax : x.regs[0] = 0) (rcx : x.regs[1] = 0) :
    PrepCert.Cert w l 15 x (fun y => y = target x.ram (bootSecretKeyLen w)) := by
  have hf : clearStatusFlags x.flags = 2 :=
    eq_of_clearDirectionFlag_eq flags ((dfBit_clearStatusFlags _).trans df)
  refine (clear w l x ip).bind (k := 2) ?_
  rintro ⟨pc,r,f,m⟩ ⟨hp,hm,hr,hf'⟩
  change pc = 0x200394 at hp
  change m = x.ram at hm
  change r = cleared x.regs at hr
  change clearStatusFlags f = clearStatusFlags x.flags at hf'
  rw [clear_regs _ _ upper rsp rdx rax rcx] at hr
  subst pc m r
  exact pair w l _ _ _ bank (hf'.trans hf)

theorem overwritten (m : Ram) :
    Frame (fun p => ¬ PrepNmi.Scratch false p) (memStore m 0x123fff8 (0x20039c#64))
      (memStore (memStore m 0x123fff8 (2#64)) 0x123fff8 (0x20039c#64)) := by
  intro p _
  by_cases hit : ∃ i < 8, 0x123fff8#64 + BitVec.ofNat 64 i = p
  · obtain ⟨i,hi,rfl⟩ := hit
    exact (memStore_getElem?_self (memStore m 0x123fff8 (2#64))
      0x123fff8 (0x20039c#64) (by decide) i hi).trans
      (memStore_getElem?_self m 0x123fff8 (0x20039c#64) (by decide) i hi).symm
  · have off : ∀ i, i < 8 → 0x123fff8#64 + BitVec.ofNat 64 i ≠ p :=
      fun i hi eq => hit ⟨i,hi,eq⟩
    exact (memStore_getElem?_of_ne (memStore m 0x123fff8 (2#64))
      0x123fff8 (0x20039c#64) p off).trans
      ((memStore_getElem?_of_ne m 0x123fff8 (2#64) p off).trans
        (memStore_getElem?_of_ne m 0x123fff8 (0x20039c#64) p off).symm)

end Kernel.Proofs.Direct.PrepMsr.Final
