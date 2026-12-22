import Kernel.Proofs.SysCallAdminClock
import Kernel.Proofs.SysCallAdminOpen
import Kernel.Proofs.NicAdminSubmitScratch
import Kernel.Proofs.NicAdminSubmitDecision
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.NicAdmin.Submit (ClockStart PreparedPoll scratch)
open Kernel.Proofs.Direct.NanoTime (CallPost mhz)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {h : Nat} {dst : Addr}

abbrev PollArea (q : Addr) : Prop := Window 0x123fde8 0xe8 q

theorem PollArea.area {q : Addr} (hK : ¬ PollArea q) : ¬ Area q := by
  unfold PollArea Area Window at *
  omega

theorem PollArea.clock {q : Addr} (hK : ¬ PollArea q) : ¬ Window 0x123fde8 0x50 q := by
  unfold PollArea Window at *
  omega

theorem startTimerA (ip : x.pc = 0x209e1b) (nz : x.regs[14].setWidth 32 ≠ 0) :
    OtherCert K 6 x (ClockStart x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e1b rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e20 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e23 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e26 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip209e28 rfl unchanged rfl) with [Form.test32X,PrepMap.test32X]
  refine AvoidCert.jcc32 (markOther _ _ NicAdmin.Submit.ip209e2b rfl unchanged rfl) 0x209f18
    0x209e31 (by decide) (by decide) (by decide) rfl ?_
  refine AvoidCert.done ⟨?_,by simp,by simp,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
    exact ite_eq_right nz
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

theorem writeScratchA (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209e31)
    (bp : x.regs[5] = 0x123fe40) (ptr : x.regs[12] = dst) (tag : x.regs[2] = bump h) :
    OtherCert K 2 x (fun y => y.pc = 0x209e39 ∧ y.regs = x.regs ∧
      y.ram = scratch 0x123fe48 dst h x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e31 rfl unchanged rfl) with
    [Form.store64,bp,ptr]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e35 rfl unchanged rfl) with
    [Form.store64,bp,tag]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  exact .done ⟨rfl,rfl,rfl⟩

theorem acqOffsetA (ip : x.pc = 0x209e39) (tag : x.regs[2] = bump h) (hh : h < 13) :
    OtherCert K 2 x (fun y => y.pc = 0x209e3e ∧ y.regs[0] = bump (h*64) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e39 rfl unchanged rfl) with [tag]
  slot_avoid_step (markOther _ _ ip209e3b rfl unchanged rfl) with [PrepPci.shl32]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact Direct.NicAdmin.Submit.shifted hh _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem setOwnerAddressA (ip : x.pc = 0x209e3e) (hh : h < 13)
    (off : x.regs[0] = bump (h*64)) (base : x.regs[1] = 0x1601000) :
    OtherCert K 2 x (fun y => y.pc = 0x209e49 ∧ y.regs[12] = bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3 ∧
      KeepsRegs [12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e3e rfl unchanged rfl) with [off,base]
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e42 rfl unchanged rfl) with []
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simpa using Direct.NicAdmin.Submit.acqOwnerAddress hh
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem startCountA (ip : x.pc = 0x209e49) :
    OtherCert K 2 x (fun y => y.pc = 0x209e50 ∧
      y.regs[14] = (x.regs[14].setWidth 32 - 1#32).setWidth 64 ∧
      KeepsRegs [14] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip209e49 rfl unchanged rfl) with
    [Form.dec32X,Form.unary32X,Form.dec_bits]
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e4c rfl unchanged rfl) with [Form.nop]
  refine .done ⟨rfl,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem prepareA (hK : ∀ q, K q → ¬ Area q) (hh : h < 13) (ip : x.pc = 0x209e1b)
    (bp : x.regs[5] = 0x123fe40) (ptr : x.regs[12] = dst) (tag : x.regs[13] = bump h)
    (nz : x.regs[14].setWidth 32 ≠ 0) :
    OtherCert K 14 x (PreparedPoll 0x123fe48 dst h x) := by
  refine (startTimerA ip nz).bind (k := 8) fun u init => ?_
  refine (writeScratchA (x := u) hK init.pc
    ((init.keep 5 (by decide) (by decide)).trans bp)
    ((init.keep 12 (by decide) (by decide)).trans ptr)
    (init.tag.trans tag)).bind (k := 6) ?_
  rintro v ⟨pc,regs,mem⟩
  refine (acqOffsetA (x := v) (h := h) pc (by rw [regs,init.tag,tag]) hh).bind (k := 4) ?_
  rintro z ⟨next,off,keep,ram⟩
  refine (setOwnerAddressA next hh off ((keep 1 (by decide) (by decide)).trans
    (by rw [regs,init.cx]))).bind (k := 2) ?_
  rintro t ⟨dec,addr,pres,eq⟩
  refine (startCountA dec).weaken ?_
  rintro y ⟨load,left,last,same⟩
  rw [regs] at keep
  have mid : KeepsRegs [0,1,2,12,13] x.regs t.regs :=
    (init.keep.mono (by simp)).trans ((keep.mono (by simp)).trans (pres.mono (by simp)))
  refine ⟨load,(last 12 (by decide) (by decide)).trans addr,?_,?_,
    (mid.mono (by simp)).trans (last.mono (by simp)),?_⟩
  · rw [last 13 (by decide) (by decide),pres 13 (by decide) (by decide),
      keep 13 (by decide) (by decide),init.time]
  · rw [left,mid 14 (by decide) (by decide)]
  · rw [same,eq,ram,mem,init.ram]

theorem site209e16 : NanoTime.Invocation 0x209e16 0x209e1b :=
  ⟨0xffffcf45,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site209e5c : NanoTime.Invocation 0x209e5c 0x209e61 :=
  ⟨0xffffceff,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem pollStartA (hK : ∀ q, K q → ¬ PollArea q) (hh : h < 13) (ip : x.pc = 0x209e16)
    (sp : x.regs[4] = 0x123fe00) (bp : x.regs[5] = 0x123fe40) (ptr : x.regs[12] = dst)
    (tag : x.regs[13] = bump h) (cnt : x.regs[14].setWidth 32 ≠ 0) (nz : mhz x.ram ≠ 0) :
    OtherCert K 33 x (fun y => ∃ c tick, CallPost 0x123fde8 0x209e1b x tick c ∧
      PreparedPoll 0x123fe48 dst h c y) := by
  refine (Clock.invokeA (fun q k => PollArea.clock (hK q k)) site209e16 rfl rfl
    ip sp nz).bind (k := 14) fun c ⟨tick,post⟩ => ?_
  refine (prepareA (fun q k => PollArea.area (hK q k)) hh post.pc
    ((post.regs 5 (by decide) (by decide)).trans bp)
    ((post.regs 12 (by decide) (by decide)).trans ptr)
    ((post.regs 13 (by decide) (by decide)).trans tag)
    (by rw [post.regs 14 (by decide) (by decide)]; exact cnt)).weaken fun y hy => ⟨c,tick,post,hy⟩

def PollP (q : Addr) : Prop :=
  Kernel.Proofs.Registry.roleBytes q ∨ (Inputs q ∧ ¬ PollArea q)

theorem PollP.input {q : Addr} (hp : Kernel.Proofs.Direct.NetRun.DenialVisit.Widen PollP q) :
    Inputs q := by
  refine Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input (fun _ hp => ?_) q hp
  rcases hp with role | ⟨inp,_⟩
  · exact Kernel.Proofs.Registry.PC.Journal.kept_input (.inl role)
  · exact inp

theorem PollP.area {q : Addr} (hp : Kernel.Proofs.Direct.NetRun.DenialVisit.Widen PollP q) :
    ¬ PollArea q := by
  rcases hp with (role | ⟨_,away⟩) | passive
  · have := Kernel.Proofs.Registry.role_below role
    unfold PollArea Window
    omega
  · exact away
  · have := passive.bounds
    unfold PollArea Window
    omega

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
