import Kernel.Proofs.ProcRecoveryCheckBlocks
import Kernel.Proofs.NanoTimeLoad

namespace Kernel.Proofs.Direct.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip20626d : Site 0x20626d (Form.subLoad64 0x48 6 (.base 7 (.d8 8))) :=
  ⟨Form.subLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.subLoad64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

variable {s ph size : Addr} {x y : View}

theorem offsetBound (h : Caller s ph size x) (a : Sizes s ph size x y)
    (pc : y.pc = 0x20626d) :
    Cert 2 y (fun z => Sizes s ph (size - phOff x.ram ph) x z ∧
      z.pc = target (offsetBad x.ram ph size) 0x206273) := by
  have off : memLoad y.ram (ph + 8#64) 64 = phOff x.ram ph := by
    rw [a.mem]
    exact h.read 8 (by decide)
  apply Cert.atPc pc
  reg_step ip20626d with [Form.subLoad64,a.di,a.si,off]
  · exact (h.field 8 (by decide)).1
  direct_jcc ip206271 to 0x2062ac else 0x206273
  apply Cert.done
  refine ⟨⟨⟨?_,a.regs.trans ?_,a.mem,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · simpa using a.sp
  · intro j hj keep
    have si : 6 ≠ j := fun e => keep (by simp [scratch,e])
    simp [si]
  · simpa using a.error
  · simpa using a.di
  · simp <;> rfl
  · simpa using a.file
  · simpa using a.len
  · rfl

def early (m : Ram) (ph size : Addr) :=
  big m ph || (empty m ph || (offsetBad m ph size || (shortFile m ph size || outside m ph)))

theorem valid_eq (m : Ram) (ph size : Addr) :
    valid m ph size = !(early m ph size || overflow m ph) := by
  simp only [valid,early,Bool.or_assoc]

def scanCost (m : Ram) (ph size : Addr) : Nat :=
  7 + if big m ph then 2 else
  2 + if empty m ph then 2 else
  2 + if offsetBad m ph size then 2 else
  2 + if shortFile m ph size then 2 else
  5 + if outside m ph then 2 else 1

def AtLimit (s ph : Addr) (x y : View) :=
  Address s ph userMmapBase x y ∧ y.pc = 0x20629c

theorem scan (h : Caller s ph size x) :
    Cert (scanCost x.ram ph size) x
      (if early x.ram ph size then Post s ph x false else AtLimit s ph x) := by
  unfold scanCost early
  refine (start h).bind ?_
  rintro y ⟨a,pc⟩
  by_cases b : big x.ram ph = true
  · simp only [b,Bool.true_or,↓reduceIte]
    exact reject h a.toActive (by simpa only [target,b,↓reduceIte] using pc)
  have nb := Bool.eq_false_iff.mpr b
  simp only [nb,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  refine (testSize a (by simpa only [target,ite_eq_right b] using pc)).bind ?_
  rintro z ⟨c,ip⟩
  by_cases e : empty x.ram ph = true
  · simp only [e,Bool.true_or,↓reduceIte]
    exact reject h c.toActive (by simpa only [target,e,↓reduceIte] using ip)
  have ne := Bool.eq_false_iff.mpr e
  simp only [ne,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  refine (offsetBound h c (by simpa only [target,ite_eq_right e] using ip)).bind ?_
  rintro u ⟨d,sub⟩
  by_cases o : offsetBad x.ram ph size = true
  · simp only [o,Bool.true_or,↓reduceIte]
    exact reject h d.toActive (by simpa only [target,o,↓reduceIte] using sub)
  have no := Bool.eq_false_iff.mpr o
  simp only [no,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  refine (fileBound d (by simpa only [target,ite_eq_right o] using sub)).bind ?_
  rintro v ⟨f,cmp⟩
  by_cases t : shortFile x.ram ph size = true
  · simp only [t,Bool.true_or,↓reduceIte]
    exact reject h f.toActive (by simpa only [target,t,↓reduceIte] using cmp)
  have nt := Bool.eq_false_iff.mpr t
  simp only [nt,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  refine (addressBound h f (by simpa only [target,ite_eq_right t] using cmp)).bind ?_
  rintro w ⟨g,va,len,branch⟩
  by_cases r : outside x.ram ph = true
  · rw [ite_eq_left r,ite_eq_left r]
    exact reject h g (by simpa only [target,ite_eq_left r] using branch)
  rw [ite_eq_right r,ite_eq_right r]
  exact setLimit g va len (by simpa only [target,ite_eq_right r] using branch)

end Kernel.Proofs.Direct.ProcRecovery.Check
