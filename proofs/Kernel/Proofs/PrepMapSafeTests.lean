import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapSafeSites
import Kernel.Proofs.PrepMapBranch
import Kernel.Proofs.PrepMapStack

namespace Kernel.Proofs.Direct.PrepMap.Safe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {w : InitialWorld} {l : Loader} {r : PhysRange} {x : View}

structure Ready (x y : View) : Prop where
  pop : y.pc = 0x20aeb7 ∨ y.pc = 0x20aed7
  ax : y.regs[0] = 1
  keep : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

theorem last (ip : x.pc = 0x20aecc) (di : x.regs[7] = r.base)
    (ok : condHolds 3 (cmpSpec (spanLo r) 0x21a00000) = true) :
    PrepCert.Cert w l 3 x (Ready x) := by
  cases x with
  | mk pc rs flags ram =>
    change pc = _ at ip
    subst pc
    change rs[7] = _ at di
    refine .step ip20aecc rfl trivial
      (fun _ => ⟨show inText 0x20aece by unfold inText; decide,trivial⟩) fun _ =>
      .step ip20aece rfl trivial
      (fun _ => ⟨show inText 0x20aed4 by unfold inText; decide,trivial⟩) fun _ =>
      .step ip20aed4 rfl trivial
      (fun _ => ⟨show inText 0x20aed7 by unfold inText; decide,trivial⟩) fun _ =>
      .done ⟨.inr rfl,?_,?_,rfl⟩
    · have flag : condHolds 3 (cmpSpec (rs[7].setWidth 32) 0x21a00000) = true := by
        rw [di]; exact ok
      prep_regs [PrepCert.Form.setByte,PrepParams.byteWrite,cmpImm32,StatusFlags.ofRFLAGS_store]
      change mergeGPR 8 (setccSpec (condHolds 3 (cmpSpec (rs[7].setWidth 32) 0x21a00000))) 0 = 1
      rw [flag]; rfl
    · intro j hj fresh
      have ne : 0 ≠ j := by simp at fresh; omega
      simp only [PrepCert.Form.setByte,PrepParams.byteWrite,Effect.apply,View.put,
        Form.xor32,cmpImm32,Form.flagOp,Vector.getElem_set]
      split <;> first | rfl | (rename_i eq; exact (ne eq).elim)

theorem upper (safe : SafeSpan r) (ip : x.pc = 0x20aeb9)
    (ax : x.regs[0] = 1) (di : x.regs[7] = r.base) (si : x.regs[6].setWidth 32 = spanHi r)
    (lo : condHolds 2 (cmpSpec r.base 0x62b000) = false)
    (hi : condHolds 2 (cmpSpec (spanHi r) 0x1200001) = true ∨
      (condHolds 2 (cmpSpec (spanHi r) 0x1200001) = false ∧
       condHolds 3 (cmpSpec (spanLo r) 0x21a00000) = true)) :
    PrepCert.Cert w l (if condHolds 2 (cmpSpec (spanHi r) 0x1200001) then 5 else 8)
      x (Ready x) := by
  cases x with
  | mk pc rs flags ram =>
    change pc = _ at ip
    subst pc
    change rs[7] = _ at di
    change rs[6].setWidth 32 = _ at si
    have wide : (rs[7].setWidth 32).setWidth 64 = r.base := by
      rw [di]; exact spanLo_wide safe
    let moved : Regs := Vector.set rs 1 ((rs[7].setWidth 32).setWidth 64)
    have cx : moved[1] = r.base := by simp [moved]; exact wide
    have ax' : moved[0] = 1 := by simp [moved]; exact ax
    have di' : moved[7] = r.base := by simp [moved]; exact di
    have si' : moved[6].setWidth 32 = spanHi r := by simp [moved]; exact si
    have keep : KeepsRegs [0,1] rs moved := by
      intro j hj fresh
      have ne : 1 ≠ j := by simp at fresh; omega
      simp [moved,ne]
    rcases hi with yes | ⟨no,ok⟩
    · rw [yes]
      refine .step ip20aeb9 rfl trivial
        (fun _ => ⟨show inText 0x20aebb by unfold inText; decide,trivial⟩) fun _ => ?_
      map_flag ip20aebb ip20aec2 false to 0x20aec4
      · change condHolds 2 (cmpSpec moved[1] 0x62b000) = false
        rw [cx]; exact lo
      map_flag ip20aec4 ip20aeca true to 0x20aeb7
      · change condHolds 2 (cmpSpec (moved[6].setWidth 32) 0x1200001) = true
        rw [si']; exact yes
      exact .done ⟨.inl rfl,ax',keep,rfl⟩
    · rw [no]
      refine .step ip20aeb9 rfl trivial
        (fun _ => ⟨show inText 0x20aebb by unfold inText; decide,trivial⟩) fun _ => ?_
      map_flag ip20aebb ip20aec2 false to 0x20aec4
      · change condHolds 2 (cmpSpec moved[1] 0x62b000) = false
        rw [cx]; exact lo
      map_flag ip20aec4 ip20aeca false to 0x20aecc
      · change condHolds 2 (cmpSpec (moved[6].setWidth 32) 0x1200001) = false
        rw [si']; exact no
      refine PrepCert.Cert.weaken (last rfl di' ok) ?_
      exact fun y h => ⟨h.pop,h.ax,keep.trans h.keep,h.mem⟩

end Kernel.Proofs.Direct.PrepMap.Safe

namespace Kernel.Proofs.Direct.PrepMap.Safe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def cost (r : PhysRange) : Nat :=
  if condHolds 2 (cmpSpec (spanHi r) 0x9e001) then 2
  else if condHolds 3 (cmpSpec (spanHi r) 0x200001) then
    (if condHolds 2 (cmpSpec (spanHi r) 0x1200001) then 5 else 8) + 6
  else 6

theorem tests {w : InitialWorld} {l : Loader} {r : PhysRange} {x : View}
    (safe : SafeSpan r) (ip : x.pc = 0x20ae9f)
    (ax : x.regs[0] = 1) (di : x.regs[7] = r.base) (si : x.regs[6].setWidth 32 = spanHi r) :
    PrepCert.Cert w l (cost r) x (Ready x) := by
  apply PrepCert.Cert.atPc ip
  unfold cost
  rcases windows safe with yes | ⟨no,lo,mid | ⟨up,lim,rest⟩⟩
  · rw [yes]
    map_flag ip20ae9f ip20aea5 true to 0x20aeb7
    · change condHolds 2 (cmpSpec (x.regs[6].setWidth 32) 0x9e001) = true
      rw [si]; exact yes
    exact .done ⟨.inl rfl,ax,KeepsRegs.refl _ _,rfl⟩
  · rw [no,mid]
    map_flag ip20ae9f ip20aea5 false to 0x20aea7
    · change condHolds 2 (cmpSpec (x.regs[6].setWidth 32) 0x9e001) = false
      rw [si]; exact no
    map_flag ip20aea7 ip20aead false to 0x20aeaf
    · change condHolds 2 (cmpSpec (x.regs[7].setWidth 32) 0x100000) = false
      rw [di]; exact lo
    map_flag ip20aeaf ip20aeb5 false to 0x20aeb7
    · change condHolds 3 (cmpSpec (x.regs[6].setWidth 32) 0x200001) = false
      rw [si]; exact mid
    exact .done ⟨.inl rfl,ax,KeepsRegs.refl _ _,rfl⟩
  · rw [no,up]
    map_flag ip20ae9f ip20aea5 false to 0x20aea7
    · change condHolds 2 (cmpSpec (x.regs[6].setWidth 32) 0x9e001) = false
      rw [si]; exact no
    map_flag ip20aea7 ip20aead false to 0x20aeaf
    · change condHolds 2 (cmpSpec (x.regs[7].setWidth 32) 0x100000) = false
      rw [di]; exact lo
    map_flag ip20aeaf ip20aeb5 true to 0x20aeb9
    · change condHolds 3 (cmpSpec (x.regs[6].setWidth 32) 0x200001) = true
      rw [si]; exact up
    refine PrepCert.Cert.weaken (upper safe rfl ax di si lim rest) ?_
    exact fun y h => ⟨h.pop,h.ax,h.keep,h.mem⟩

end Kernel.Proofs.Direct.PrepMap.Safe
