import X86Proofs.Core.BvKernel.Tactic
import Kernel.Spec.GrubBoot.Pci

namespace Kernel.Proofs.Direct.PrepPci
open Kernel.Spec.Platform Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {h : Hardware} {i : Nat}

def barAddr (i : Nat) : UInt32 := (0x80300010 + 4 * i).toUInt32

def barState (i : Nat) (bars : List UInt32) : Pci :=
  { latch := barAddr i, bars }

def updating (before after : List UInt32) (i : Nat) : List UInt32 :=
  after.take i ++ before.drop i

theorem select (p : Pci) (addr : UInt32) (ok : ({p with latch := addr} : Pci).selected = true) :
    transaction h p [] [⟨0xcf8,4,addr⟩] = some {p with latch := addr} := by
  rw [transaction]
  simp only [ok]
  rfl

theorem read (p : Pci) (ok : p.selected = true) :
    transaction h p [⟨0xcfc,4,p.read h⟩] [] = some p := by
  rw [transaction]
  simp only [ok,BEq.refl]
  rfl

private theorem indices (hi : i < 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  omega

private theorem bar_fields (hi : i < 6) (bars : List UInt32) :
    (barState i bars).bar = true ∧
    (barState i bars).selected = true ∧
    ((barState i bars).reg - PciReg.bar0) / 4 = i := by
  change (barState i []).bar = true ∧ (barState i []).selected = true ∧
    ((barState i []).reg - PciReg.bar0) / 4 = i
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem bar_target (hi : i < 6) (bars : List UInt32) :
    ((barState i bars).bdf == endpoint) = true ∧
    ((barState i bars).reg == PciReg.command) = false := by
  change ((barState i []).bdf == endpoint) = true ∧
    ((barState i []).reg == PciReg.command) = false
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem bar_selected (hi : i < 6) (bars : List UInt32) : (barState i bars).selected = true := by
  exact (bar_fields hi bars).2.1

theorem bar_read (hi : i < 6) (bars : List UInt32) :
    (barState i bars).read h = bars.getD i 0 := by
  obtain ⟨bar,_,idx⟩ := bar_fields hi bars
  rw [Pci.read,ite_eq_left bar,idx]
  rfl

theorem six (hc : h.Contract) : ∃ a b c d e f, h.barMasks = [a,b,c,d,e,f] := by
  unfold Hardware.Contract at hc
  generalize h.barMasks = m at *
  rcases m with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | tail⟩⟩⟩⟩⟩⟩ <;>
    simp at hc
  exact ⟨a,b,c,d,e,f,rfl⟩

theorem probe (hc : h.Contract) (hi : i < 6) :
    transaction h (barState i (updating resetBars h.barMasks i)) [] [⟨0xcfc,4,0xffffffff⟩] =
      some (barState i (updating resetBars h.barMasks (i+1))) := by
  rw [transaction]
  simp only [bar_selected hi,(bar_fields hi _).1,(bar_fields hi _).2.2,
    (bar_target hi _).1,(bar_target hi _).2]
  obtain ⟨a,b,c,d,e,f,eq⟩ := six hc
  cases h with
  | mk cfg masks =>
    change masks = _ at eq
    subst masks
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem reset_word (x y : UInt32) : ((x &&& y) ||| x) = x := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or,UInt32.toBitVec_and]
  bv_kernel

theorem reset (hc : h.Contract) (hi : i < 6) :
    transaction h (barState i (updating h.barMasks resetBars i)) []
        [⟨0xcfc,4,resetBars.getD i 0⟩] =
      some (barState i (updating h.barMasks resetBars (i+1))) := by
  rw [transaction]
  simp only [bar_selected hi,(bar_fields hi _).1,(bar_fields hi _).2.2,
    (bar_target hi _).1,(bar_target hi _).2]
  obtain ⟨a,b,c,d,e,f,eq⟩ := six hc
  cases h with
  | mk cfg masks =>
    change masks = _ at eq
    subst masks
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg (fun v => some (barState 0 [v,b,c,d,e,f])) (reset_word 0 a)
    · exact congrArg (fun v => some (barState 1 [0,v,c,d,e,f])) (reset_word 0 b)
    · exact congrArg (fun v => some (barState 2 [0,0,v,d,e,f])) (reset_word 12 c)
    · exact congrArg (fun v => some (barState 3 [0,0,12,v,e,f])) (reset_word 0 d)
    · exact congrArg (fun v => some (barState 4 [0,0,12,0,v,f])) (reset_word 0 e)
    · exact congrArg (fun v => some (barState 5 [0,0,12,0,0,v])) (reset_word 0 f)

theorem place (matched : h.barMasks = masks) (hi : i < 6) :
    transaction h (barState i (updating resetBars placed i)) [] [⟨0xcfc,4,placed.getD i 0⟩] =
      some (barState i (updating resetBars placed (i+1))) := by
  have value : ((placed.getD i 0 &&& masks.getD i 0) ||| resetBars.getD i 0) =
      placed.getD i 0 := by
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [transaction]
  simp only [bar_selected hi,(bar_fields hi _).1,(bar_fields hi _).2.2,
    (bar_target hi _).1,(bar_target hi _).2,matched,value]
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def commandState (cmd : UInt16) : Pci := { latch := 0x80300004, bars := placed, command := cmd }

theorem enable :
    transaction h (commandState 0) [] [⟨0xcfc,2,6⟩] = some (commandState 6) := by
  rfl

theorem readCommand (p : Pci) :
    (Pci.read {p with latch := 0x80300004} h).toUInt16 = p.command := by
  have bar : ({p with latch := 0x80300004} : Pci).bar = false := by
    change (commandState 0).bar = false
    decide +kernel
  rw [Pci.read,ite_eq_right (by simp [bar])]
  rw [ite_eq_left (by
    change ((commandState 0).bdf == endpoint && (commandState 0).reg == PciReg.command) = true
    decide +kernel)]
  change ((h.config endpoint PciReg.command &&& 0xffff0000) ||| p.command.toUInt32).toUInt16 =
    p.command
  apply UInt16.toBitVec_inj.mp
  simp only [UInt32.toBitVec_toUInt16,UInt32.toBitVec_or,UInt32.toBitVec_and,
    UInt16.toBitVec_toUInt32]
  bv_kernel

end Kernel.Proofs.Direct.PrepPci
