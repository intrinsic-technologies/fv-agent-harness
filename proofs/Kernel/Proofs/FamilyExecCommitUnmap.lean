import Kernel.Proofs.FamilyExecCommitUnmapSites
import Kernel.Proofs.PrepCleanupUnmapCerts
import Kernel.Proofs.FamilyVmTick
import Kernel.Proofs.UserMapRunMatched
import Kernel.Proofs.NicAdminMacStrongSteps
import Kernel.Proofs.FamilyExecCommitImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open SlotModel.UserAlloc.Vm (JRun reloadRunJ VmLog)
open SlotModel.SysTransition (GuardBytes same_current)
open Direct.ProcessRun (lm field fieldAddr field_nat role_eq)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x z r u : View} {i : Fin 16} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b a c : PlatformState} {k j n l : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem execLoadBack (back : Direct.Schedule.Back z 0x2016ef r)
    (load : Direct.RoleLoader.LoadCall 0x123fe40 r u) :
    Direct.RoleLoader.LoadCall 0x123fe40 z u := by
  refine ⟨load.pc,load.rsp,load.procArg.trans (back.keep 3 (by decide) (by decide)),
    load.source.trans (back.keep 15 (by decide) (by decide)),
    load.info.trans (back.keep 14 (by decide) (by decide)),?_,by rw [load.mem,back.ram]⟩
  intro q hq free
  refine (load.regs q hq free).trans (back.keep q hq ?_)
  simp at free
  simpa using free.2.1

theorem ImageCommitStart.unmap (h : ImageCommitStart i x)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : Direct.UserState.Tree x.ram i)
    (active : Direct.UserMap.current x.ram i = true)
    (root : memLoad x.ram (Direct.UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    JRun i 131115 x (Direct.RoleLoader.ElfCall i 0x123fe40 0x201c36 x) := by
  refine (JRun.cert i h.unmapCall).bind (m := 131103) fun y call => ?_
  have caller := call.caller Direct.RoleLoader.exec_stack h.arg layout tree (fun _ => root)
  have same : Direct.UserMap.current y.ram i = true :=
    (call.current Direct.RoleLoader.exec_stack i).trans active
  have reset := Journal.Checked.SlotModel.UserMap.user_unmap_all caller
  rw [ite_eq_left same] at reset
  refine (JRun.cert i reset).bind (m := 6) fun z done => ?_
  have sp := done.sp.trans (ite_eq_left same)
  have area : Inside Inputs z.regs[4] 8 := sp.symm ▸ caller.returnWord
  have rd : memLoad z.ram z.regs[4] 64 = 0x2016ef := sp.symm ▸ done.fetch
  refine (reloadRunJ (done.pc.trans (ite_eq_left same)) (done.root same) area rd
    caller.target).bind (m := 4) fun r back => ?_
  have rsp : r.regs[4] = 0x123fe40 + 16 := by rw [back.sp,sp]; rfl
  exact (JRun.cert i (execLoadSetup back.pc rsp)).weaken fun _ load =>
    Direct.RoleLoader.elf_call Direct.RoleLoader.exec_stack h.arg h.ret call done
      (execLoadBack back load)

theorem ExecImageVisit.guards (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitEntry w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external c.cpu.external := by
  refine (cut.frame.mono ?_).trans (v.frame.mono ?_)
  · intro p hp
    refine ⟨hp.input,hp.outside i,?_⟩
    unfold ExecPre.ExecPreScratch
    rcases hp with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega
  · intro p hp
    rcases hp with cur | ⟨s,role⟩
    · exact .inl (by unfold Window at cur ⊢; omega)
    · exact .inr (.inl ⟨s,by unfold Window at role ⊢; omega⟩)

theorem ExecImageVisit.active (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitEntry w e sig b k i ip j a) :
    Direct.UserMap.current c.cpu.external i = true := by
  obtain ⟨_,_,_,ent,_⟩ := cut.route
  have cur := (same_current (v.guards cut)).trans ent.origin.current
  exact (Direct.UserMap.current_iff cur i).mpr rfl

theorem ExecImageVisit.root (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitEntry w e sig b k i ip j a) :
    memLoad c.cpu.external (Direct.UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i := by
  have addr : Direct.UserMap.cr3Addr i = fieldAddr i 728 := by
    apply BitVec.eq_of_toNat_eq
    rw [Direct.UserMap.cr3_nat,field_nat i (by omega)]
  rw [addr]
  refine (v.frame.load ?_).trans cut.peers.active.root
  unfold Inside
  rw [field_nat i (by decide : 728 ≤ 912)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨i,by unfold Window; omega⟩)⟩

structure ExecUnmapped (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (c : PlatformState)
    (t : Nat) (d : PlatformState) : Prop where
  path : Span e sig (VmLog w e sig b) l c t d
  elapsed : l + 131115 ≤ t
  ready : Ready w e d
  kernel : KernelState d
  kept : Kept c d
  data : DataKept c d
  caller : ∃ u, Direct.RoleLoader.ElfCall i 0x123fe40 0x201c36 (view c) u ∧ Matches u (view d)

theorem ExecImageVisit.unmapPlan (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitEntry w e sig b k i ip j a) :
    Resume.PlanCost e sig (VmLog w e sig b) 131115 l c (ExecUnmapped w e sig b i l c) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := v.call.unmap v.resources.io.data (v.selected.image.slots i)
    (v.active cut) (v.root cut)
  refine (plan.run (model := b) (i := l) (sig := sig) (kernelHandler here.boot.2.1)
    v.selected.ready v.selected.kernel (.refl _) v.selected.root).history.weaken ?_
  rintro _ _ ⟨path,elapsed,rd,sd,kd,dd,call⟩
  exact ⟨path,elapsed,rd,sd,kd,dd,call⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
