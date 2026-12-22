import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.RegistryPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}

open Direct.SlotModel

def KernelCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ x, PC.Cert SlotModel.Site n x Q ∧ Matches x (view c)

theorem kernelNormal :
    Resume.Normal e sig (protect (KernelChecked w e sig)) (Resume.Eligible sig) (KernelCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site.original) guard'
    rw [eq] at res
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.original,guard',tracked,t,issue,svc⟩
    exact ⟨n,c,o,rfl,edge,⟨.inr ⟨op,ret⟩,fun eq => site.skip (atSite.symm.trans eq)⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (protect (KernelChecked w e sig)) (Resume.Eligible sig) (KernelCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,x,proof,mt⟩ more go
  have no : skip a := fun eq => proof.next more (mt.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.original.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  exact ⟨_,c,detour p.trip no (.inl (.enter p)) (.inl (.leave p)),
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem followKernel (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (proof : PC.Cert SlotModel.Site n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (protect (KernelChecked w e sig)) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : KernelCursor w e b Q n i b := ⟨h,seg,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := KernelCursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start kernelNormal (kernelPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,y,result,my⟩

end Kernel.Proofs.Registry.PC
