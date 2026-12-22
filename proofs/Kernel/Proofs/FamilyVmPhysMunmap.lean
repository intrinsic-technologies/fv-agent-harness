import Kernel.Proofs.FamilyVmPhysBrk

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (pageUp hugeUp munmapSpan4K munmapSpan2M)
open Kernel.Proofs.Direct.UserMap (current)
open Direct.LoaderBoundary (AvoidCert)
open Unmap (chooseCost finishCost result EffectOn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x : View} {n : Nat} {st ret : Addr}

theorem punmapJ (pc : x.pc = 0x20ba90) (sp : x.regs[4] = 0x123ff18)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s) (arena : Arena s x.ram)
    (al : x.regs[6].toNat % 4096 = 0) (nz : x.regs[2] ≠ 0)
    (ra : memLoad x.ram 0x123ff18 64 = 0x200cae)
    {m : Ram} (fr : Frame (fun p => ¬ Window 0x123fe18 256 p) m x.ram) :
    PRRun s (chooseCost s x + finishCost s x.regs[6] x.regs[2] m) x
      (Unmap.Returned s x (result s x.regs[6] x.regs[2])) := by
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Unmap.choose pc sp proc arena)).bind fun y h => ?_
  cases h with
  | rejected miss fail check =>
    rw [finishCost,ite_eq_right miss,ite_eq_right fail,result,
      ite_eq_right (fun h => Or.elim h miss fail)]
    exact .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Unmap.rejected s check ra)
  | small fit c =>
    have caller := munmapCaller arena proc c (by decide)
    have run := prangeJ caller (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.munmap4K arena proc c fit al nz)
    have span := munmapSpan4K fit.1 al nz fit.2
    have frame := fr.trans (callScratch c)
    rw [costSmall,cost4K_eq caller.room span.le span.bound frame,scratch_current frame] at run
    rw [finishCost,ite_eq_left fit,result,ite_eq_left (Or.inl fit)]
    exact run.bind fun _ r => .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Unmap.endSmall c r ra)
  | huge fit c =>
    have miss : ¬ Direct.UserAlloc.Unmap.fits x.regs[6] x.regs[2] := by
      intro small
      have := small.1.2
      have := fit.1
      omega
    have caller := munmapCaller arena proc c (by decide)
    have run := prangeJ caller (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.munmap2M arena proc c fit.1 fit.2.1 nz fit.2.2.2)
    have span := munmapSpan2M fit.1 fit.2.1 nz fit.2.2.2
    have bound := Nat.le_trans span.bound (UserImage.hugePages_bound s)
    have frame := fr.trans (callScratch c)
    rw [costHuge,cost2M_eq caller.room span.le bound frame,scratch_current frame] at run
    rw [finishCost,ite_eq_right miss,ite_eq_left fit,result,ite_eq_left (Or.inr fit)]
    exact run.bind fun _ r => .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Unmap.endHuge c r ra)

theorem pmunmapRunJ (pc : x.pc = 0x201340) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (sp : x.regs[4] = 0x123ff18) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (a : Arena s x.ram) :
    PRRun s (munmapCost s x) x (Unmap.Returned s x (munmapResult s x.regs[6] x.regs[2])) := by
  unfold munmapCost munmapResult
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.munmap_dispatch pc proc sp ret)).bind fun y h => ?_
  have endpt := h.exit
  by_cases ok : x.regs[6].toNat % 4096 = 0 ∧ x.regs[2] ≠ 0
  · simp only [ite_eq_left ok] at endpt ⊢
    have va := h.regs 6 (by decide) (by decide)
    have len := h.regs 2 (by decide) (by decide)
    have fr := wrapperFrame h
    have body := punmapJ endpt.1 endpt.2.1 h.proc (a.scratch fr)
      (by rw [va]; exact ok.1) (by rw [len]; exact ok.2) endpt.2.2 fr
    rw [wrapperCost h,va,len] at body
    exact body.weaken fun _ r => r.wrapper h
  · simp only [ite_eq_right ok] at endpt ⊢
    exact .cert s (.done ⟨endpt.1,endpt.2.1,endpt.2.2,h.regs 3 (by decide) (by decide),
      h.regs 5 (by decide) (by decide),h.regs 12 (by decide) (by decide),
      h.regs 13 (by decide) (by decide),h.regs 14 (by decide) (by decide),
      h.regs 15 (by decide) (by decide),EffectOn.scratch (wrapperFrame h)⟩)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
