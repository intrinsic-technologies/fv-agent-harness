import Kernel.Proofs.ProcessOutRemoveWalk
import Kernel.Proofs.ProcessOutRenameResolve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.ProcessFiles (Update)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
  renaming enter → enterRead
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable {q : Kind} {m : Ram} {rs : Regs}

theorem Call.resolveOutside (h : Call q i rs m x) (resolve : ResolvePrefix) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig OutsideStep cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe40 (q.pc 42)) := by
  have fetch : memLoad (view a).ram 0x123fef8 64 = q.pc 42 := by
    refine (mt.mem.load (n := 64) ?_).trans h.ret
    slot_guard []
  have out : Resolve.Outputs (view a) 0x123fe40 := by
    constructor <;> simp only [mt.regs,h.dir,h.ino] <;> decide
  have lookup : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ResolveTick w e sig) cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe40 (q.pc 42)) := by
    refine resolve (k := k) (s := 0x123fe40) (ret := q.pc 42) handler inputs.ready ks hm (mt.pc.trans h.pc)
      (by rw [mt.regs]; exact h.sp) ⟨by decide,by decide⟩ fetch
      (by rw [mt.regs]; exact h.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
      ?_ out (by cases q <;> decide) inputs.cwd inputs.parents
    · rw [mt.regs,h.path]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,h.name]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,h.name,h.path]
      decide
  obtain ⟨n,pos,plan⟩ := lookup
  refine ⟨n,pos,plan.map ?_⟩
  intro _ _ _ _ _ hit
  exact Update.of_agree (MetaAgree.of_agreeOn (reads := ramfsInvSupport)
    (Direct.FsRun.metadata_agreement hit.2) (by simp [ramfsInvSupport]))

theorem Resolved.followOutside (h : Resolved q i rs m x)
    (filter : Frame (Window 0x62a9c0 22) m x.ram)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig OutsideStep cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  rcases h.routeOutside old uid filter with ⟨n,fail⟩ | ⟨n,j,lo,hi,parent,selected⟩
  · refine ⟨n,(walkRead (k := k) base handler rd ks hm mt fail).weaken ?_⟩
    rintro t b ⟨_,seg,_,y,result,rel⟩
    exact ⟨seg,result.actual rel⟩
  have path := walkRead (k := k) base handler rd ks hm mt selected
  suffices ∃ r, Resume.PlanCost e sig OutsideStep (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t b ⟨_,seg,mem,y,⟨pc,sel⟩,rel⟩
  obtain ⟨cost,cert⟩ := sel.editOutside pc lo hi (h.effect.tables old) h.exit
  refine ⟨cost,(walkEdit (k := t) (x := y) q lo hi (by rw [sel.ram]; exact parent) base handler
    seg.ready seg.kernel mem rel cert).weaken ?_⟩
  rintro l c ⟨_,last,_,z,out,same⟩
  exact ⟨seg.trans last,(out.actual same).before ⟨h.effect,filter⟩⟩

theorem Call.planOutside (h : Call q i rs m x) (resolve : ResolvePrefix) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig OutsideStep cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  obtain ⟨n,_,pre⟩ := h.resolveOutside (k := k) resolve mt handler inputs ks hm
  suffices ∃ r, Resume.PlanCost e sig OutsideStep (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y,post,same⟩ := res.result
  have resolved := h.resolved mt word post
  obtain ⟨r,tail⟩ := resolved.followOutside (k := j) (h.filter mt post) old uid base handler res.ready
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2⟩⟩

theorem bodyOutside (resolve : ResolvePrefix) (q : Kind)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y q.number 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig OutsideStep cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := walkRead (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enterRead q (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig OutsideStep (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planOutside (k := t) resolve rel old entry.uid entry.ret b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.filter⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
