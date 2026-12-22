import Kernel.Proofs.NicAdminCheckTail

namespace Kernel.Proofs.Direct.NicAdmin.Check
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x : View} {a : Addr} {h : Nat}

def statusCost (m : Ram) (a : Addr) :=
  if memLoad m (a+2) 8 = 0 then 7 else 3

def ownerCost (m : Ram) (a : Addr) :=
  if memLoad m (a+3) 8 = 1 then 3 + statusCost m a else 4

def cost (m : Ram) (a : Addr) (h : Nat) :=
  if memLoad m a 16 = BitVec.ofNat 16 h then 3 + ownerCost m a else 4

theorem checkStatus (ip : x.pc = 0x209eff) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (id : memLoad x.ram a 16 = BitVec.ofNat 16 h) (flags : memLoad x.ram (a+3) 8 = 1) :
    GuardCert (statusCost x.ram a) x (Checked a h x) := by
  unfold statusCost
  by_cases st : memLoad x.ram (a+2) 8 = 0
  · rw [ite_eq_left st]
    refine (status ip si buf).bind (m := 4) ?_
    rintro y ⟨s,_⟩
    have pc := s.pc
    rw [ite_eq_left st] at pc
    have ptr := (s.regs 6 (by decide) (by decide)).trans si
    refine (extended pc ptr buf).weaken ?_
    rintro z ⟨last,ax⟩
    refine ⟨⟨last.pc,s.regs.trans last.regs,last.ram.trans s.ram⟩,fun nz => ⟨id,st,flags,?_⟩⟩
    rw [s.ram] at ax
    split at ax
    · assumption
    · exact False.elim (nz (by rw [ax]; rfl))
  · rw [ite_eq_right st]
    refine (status ip si buf).weaken ?_
    rintro y ⟨s,zero⟩
    rw [ite_eq_right st] at s
    exact ⟨s,fun nz => False.elim (nz (by rw [zero]; rfl))⟩

theorem checkOwner (ip : x.pc = 0x209ef7) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (bx : x.regs[3].setWidth 32 = 1) (id : memLoad x.ram a 16 = BitVec.ofNat 16 h) :
    GuardCert (ownerCost x.ram a) x (Checked a h x) := by
  unfold ownerCost
  by_cases good : memLoad x.ram (a+3) 8 = 1
  · rw [ite_eq_left good]
    refine (owner ip si buf bx).bind fun y s => ?_
    rw [ite_eq_left good] at s
    have ptr := (s.regs 6 (by decide) (by decide)).trans si
    have next := checkStatus (h := h) s.pc ptr buf (by rw [s.ram,id]) (by rw [s.ram,good])
    rw [s.ram] at next
    exact next.weaken fun _ out => out.pre s
  · rw [ite_eq_right good]
    refine (owner ip si buf bx).bind (m := 1) fun y s => ?_
    rw [ite_eq_right good] at s
    exact (checked_zero a h s.pc).weaken fun _ out => out.pre s

theorem validate (ip : x.pc = 0x209eef) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (bx : x.regs[3].setWidth 32 = 1) (tag : x.regs[8].setWidth 32 = BitVec.ofNat 32 h)
    (hh : h < 13) : GuardCert (cost x.ram a h) x (Checked a h x) := by
  unfold cost
  by_cases id : memLoad x.ram a 16 = BitVec.ofNat 16 h
  · rw [ite_eq_left id]
    refine (ident ip si buf tag hh).bind fun y s => ?_
    rw [ite_eq_left id] at s
    have ptr := (s.regs 6 (by decide) (by decide)).trans si
    have phase : y.regs[3].setWidth 32 = 1 := by rw [s.regs 3 (by decide) (by decide),bx]
    have next := checkOwner (h := h) s.pc ptr buf phase (by rw [s.ram,id])
    rw [s.ram] at next
    exact next.weaken fun _ out => out.pre s
  · rw [ite_eq_right id]
    refine (ident ip si buf tag hh).bind (m := 1) fun y s => ?_
    rw [ite_eq_right id] at s
    exact (checked_zero a h s.pc).weaken fun _ out => out.pre s

end Kernel.Proofs.Direct.NicAdmin.Check
