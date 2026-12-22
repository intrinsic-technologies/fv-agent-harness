import Kernel.Proofs.WordCompareBounds
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip202f27 : Site 0x202f27 (Form.compare8 0x48 0xf9 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f2b : Site 0x202f2b (Form.jcc 7 0xc4) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f2d : Site 0x202f2d (Form.nop [] (.base 0 .none)) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f68 : Site 0x202f68 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202f6b : Site 0x202f6b (Form.jcc 8 0x84) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def dupExit (v : Addr) : Addr := if v = -24 then 0x202ef1 else 0x202f6d

variable {x : View} {p : Fin 16} {i : Nat}

theorem dupCheck (pc : x.pc = 0x202f27) :
    Cert 2 x (fun y => y.pc = (if 31 < x.regs[1].toNat then 0x202ef1 else 0x202f2d)
      ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip202f27 rfl trivial fun _ => ?_
  change Cert 1 ⟨0x202f2b,x.regs,(cmpSpec x.regs[1] 31).store x.flags,x.ram⟩ _
  refine Cert.jcc ip202f2b 0x202ef1 0x202f2d (by decide +kernel) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq,BitVec.reduceToNat]

theorem dupSign (hi : i < 32) (pc : x.pc = 0x202f68)
    (ax : x.regs[0] = value x.ram p i) :
    Cert 2 x (fun y => y.pc = dupExit (value x.ram p i) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip202f68 rfl trivial fun q => ?_
  change Cert 1 ⟨0x202f6b,x.regs,(testSpec (oracleBit q.oracle)
    x.regs[0] x.regs[0]).store x.flags,x.ram⟩ _
  rw [ax]
  refine Cert.jcc ip202f6b 0x202ef1 0x202f6d (by decide +kernel) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,sign _ _ _ (Nat.le_of_lt hi),decide_eq_true_eq,dupExit]

theorem dupLoop (hi : i < 32) (pc : x.pc = 0x202f2d)
    (arg : x.regs[7] = procAddr p) (idx : x.regs[1] = bump i) :
    Cert (dupCost x.ram p i + 2 + 1) x
      (Result (dupExit (value x.ram p i)) 0 [0,1] x (value x.ram p i)) := by
  apply Cert.atPc pc
  refine .issue ip202f2d rfl trivial fun _ => ?_
  change Cert (dupCost x.ram p i + 2) ⟨0x202f30,x.regs,x.flags,x.ram⟩ _
  refine (fcntl (x := ⟨0x202f30,x.regs,x.flags,x.ram⟩) p hi rfl arg idx).bind ?_
  intro y h
  have ym : y.ram = x.ram := h.ram
  have ax : y.regs[0] = value x.ram p i := h.value
  have test := dupSign (p := p) hi h.pc (by rw [ym,ax])
  refine test.weaken ?_
  rintro z ⟨zp,zr,zm⟩
  rw [ym] at zp
  exact ⟨zp,by rw [zr]; exact ax,by rw [zr]; exact h.regs,zm.trans ym⟩

def fcntlCost (m : Ram) (p : Fin 16) (i : Nat) :=
  2 + (if 31 < i then 0 else dupCost m p i + 2 + 1)

def FcntlPost (p : Fin 16) (x : View) :=
  let i := x.regs[1].toNat
  if 31 < i then Result 0x202ef1 0 [0,1] x (-22) else
    Result (dupExit (value x.ram p i)) 0 [0,1] x (value x.ram p i)

theorem fcntlRun (p : Fin 16) (pc : x.pc = 0x202f27) (arg : x.regs[7] = procAddr p)
    (invalid : x.regs[0] = -22) :
    Cert (fcntlCost x.ram p x.regs[1].toNat) x (FcntlPost p x) := by
  unfold fcntlCost
  refine (dupCheck pc).bind ?_
  rintro y ⟨yp,yr,ym⟩
  simp only [FcntlPost]
  by_cases bad : 31 < x.regs[1].toNat
  · rw [ite_eq_left bad] at yp
    rw [ite_eq_left bad,ite_eq_left bad]
    exact .done ⟨yp,by rw [yr]; exact invalid,by rw [yr]; exact .refl _ _,ym⟩
  · rw [ite_eq_right bad] at yp
    rw [ite_eq_right bad,ite_eq_right bad]
    have run := dupLoop (p := p) (i := x.regs[1].toNat) (by omega) yp
      (by rw [yr,arg]) (by rw [yr,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq])
    rw [ym] at run
    refine run.weaken ?_
    intro z h
    exact ⟨h.pc,h.value,by rw [← yr]; exact h.regs,h.ram.trans ym⟩

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
