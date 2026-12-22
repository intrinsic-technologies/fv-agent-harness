import Kernel.Proofs.KeyIstScrub
import Kernel.Proofs.LocalForms
import Kernel.Proofs.Guard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {P Q : Addr → Prop} {a b c d x y z : PlatformState} {i j k n : Nat}
variable {o r : StepObs} {s t u : BusCpu}

variable {b' : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem ip208c85 : Site 0x208c85 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

def WipeCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c out => ScrubCheck w e sig k a c out ∨
    Live.Witness w e sig 0x208c85 Form.ret k a c out

theorem WipeCheck.tracked (h : WipeCheck w e sig i a c o) : Live.Tracked w e sig i a c o :=
  h.elim ScrubCheck.tracked Live.Witness.tracked

theorem retStores (h : Live.Witness w e sig 0x208c85 Form.ret i a c o) :
    storesAt e (raiseSignal (sig i) a) = [] := by
  obtain ⟨_,issue,step,_⟩ := h.issued
  rw [step.stores,issue.raw.bus]
  rfl

theorem WipeCheck.scrub (h : WipeCheck w e sig i a c o) (ordinary : ¬ Resume.Delivered a c)
    (p : Addr) (v : UInt8) (hit : (p,v) ∈ storesAt e (raiseSignal (sig i) a)) :
    KernelLinkMap.pinned.isPrivateIst2ScrubPc a.cpu.RIP ∧
    NmiFrameBytes awsInterruptProfile p ∧ v = 0 := by
  rcases h with check | ret
  · exact check.scrub ordinary p v hit
  · rw [retStores ret] at hit
    exact (List.not_mem_nil hit).elim

theorem retPlan (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e a)
    (pc : a.cpu.RIP = 0x208c85) (g : Form.ret.guard (view a)) :
    Resume.PlanCost e sig (WipeCheck w e sig) 1 i a
      (fun k c => Live.Ready w e c ∧ ∃ l x out, k = l+1 ∧ ScrubWait w e sig i a l x ∧
        Live.Witness w e sig 0x208c85 Form.ret l x c out) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun j b => Live.Ready w e b ∧ ScrubWait w e sig i a j b) ⟨h,.start⟩ ?_ ?_
  · rintro j b _ _ ⟨hb,wait⟩ blocked
    have ip : b.cpu.RIP = 0x208c85 := wait.resumeView.pc.trans pc
    have raised := hb.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) b) :=
      fun pending => blocked ⟨pending,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,wit,ready,carry⟩ :=
      Live.measure hb ip208c85 ip (ip208c85.stable wait.resumeView g).1 clear
    exact ⟨c,o,wit.edge,.inr wit,⟨ready,j,b,o,rfl,wait,wit⟩,carry⟩
  · rintro j b _ _ ⟨hb,wait⟩ go
    have ip : b.cpu.RIP = 0x208c85 := wait.resumeView.pc.trans pc
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness hb.cpu.world he hb.cpu hb.context
      (ip.symm ▸ ip208c85.bytes.1) hb.precise hb.dma hb.bar go
    exact ⟨_,c,trip.trip.detour (.inl (.enter hb trip)) (.inl (.leave trip)),
      ⟨hb.resume trip,.pause wait hb trip⟩,trip.consumes⟩

structure WipeReturned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  steps : ∃ j d l x out, k = l+1 ∧ ScrubPost w e sig i a j d ∧ ScrubWait w e sig j d l x ∧
    Live.Witness w e sig 0x208c85 Form.ret l x c out
  ready : Live.Ready w e c
  pc : c.cpu.RIP = 0x20815d
  regs : c.cpu.GPR = Vector.set a.cpu.GPR (gprIndex 4) 0x123ffd0
  flags : c.cpu.RFLAGS = a.cpu.RFLAGS
  frame : Frame (Resume.StableByte w) a.cpu.external c.cpu.external

theorem WipeReturned.sp (h : WipeReturned w e sig i a k c) : c.cpu.GPR[4] = 0x123ffd0 := by
  rw [h.regs]
  exact Vector.getElem_set_self (by decide)

theorem wipePlan (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e a)
    (pc : a.cpu.RIP = 0x208c49) (sp : a.cpu.GPR[4] = 0x123ffc8)
    (ret : memLoad a.cpu.external 0x123ffc8 64 = 0x20815d) :
    Resume.PlanCost e sig (WipeCheck w e sig) 6 i a (WipeReturned w e sig i a) := by
  have stores := (scrubPlan (sig := sig) (i := i) he h pc).map
    (Q := WipeCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)
  refine stores.bind (m := 1) fun {j d} post => ?_
  let v : View := {view a with pc := 0x208c85}
  have mt : Matches v (view d) := ⟨post.pc,post.regs,post.flags,
    post.frame.mono fun _ hp => Inputs.stable h.cpu.world hp⟩
  have stack : v.sp = 0x123ffc8 := sp
  have g : Form.ret.guard v := by
    change Inside Inputs v.sp 8 ∧ (memLoad a.cpu.external v.sp 64).toNat < 2^30
    rw [stack,ret]
    exact ⟨by direct_bounds,by decide⟩
  refine (retPlan (sig := sig) (i := j) he post.ready post.pc (ip208c85.stable mt g).1).weaken ?_
  rintro k c ⟨ready,l,x,out,rfl,wait,wit⟩
  have res := wit.resultFrom ip208c85 (mt.trans wait.resumeView) g
  refine ⟨⟨j,d,l,x,out,rfl,post,wait,wit⟩,ready,?_,?_,res.flags,?_⟩
  · have ip : c.cpu.RIP = memLoad a.cpu.external v.sp 64 := res.pc
    rw [ip,stack,ret]
  · have regs : c.cpu.GPR = Vector.set a.cpu.GPR (gprIndex 4) (BitVec.add v.sp 8#64) := res.regs
    rw [regs,stack]; rfl
  · obtain ⟨_,issue,svc⟩ := wit.service
    have ram : _ = x.cpu.external :=
      issue.ram.trans (show (raiseSignal (sig l) x).cpu.external = x.cpu.external from
        (raised_fields (sig l) x).2.2.2.2.1)
    have mem := svc.frame
    rw [ram] at mem
    exact (post.frame.trans wait.frame).trans (mem.mono fun _ hp => hp.2)

end Kernel.Proofs.Direct.KeyHandoff
