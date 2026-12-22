import Kernel.Proofs.FamilyPathsRemoveHandlerSlot
import Kernel.Proofs.FamilyPathsResolveFilter
import Kernel.Proofs.FamilyPathsRemoveFilterRoute
import Kernel.Proofs.FamilyPathsRmdirFilterEdit
import Kernel.Proofs.FamilyPathsUnlinkFilterEdit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable {q : Kind} {m : Ram} {rs : Regs}

theorem Selected.editF {j : Nat} (sel : Selected q i rs m j x) (pc : x.pc = q.edit)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) :
    ∃ cost, Registry.PC.PhysicalJournal.Cert cost x (PathResultF rs m) := by
  cases q
  · exact sel.rmdirF pc lo hi old exit
  · exact sel.unlinkF pc lo hi old exit

theorem Call.filter (h : Call q i rs m x) (mt : Matches x y)
    {z : View} (post : Resolve.Linked.Post y 0x123fe40 (q.pc 42) z) :
    Frame (Window 0x62a9c0 22) m z.ram := by
  have front : Frame (Window 0x62a9c0 22) m x.ram := by
    refine h.frame.mono ?_
    intro p hp
    unfold Window at hp ⊢
    omega
  have out : Resolve.Outputs y 0x123fe40 := by
    constructor <;> simp only [mt.regs,h.dir,h.ino] <;> decide
  refine front.trans ((PathEffectF.inputs mt.mem).filter.trans
    (post.original.filter ⟨by decide,by decide⟩ ?_ ?_ out))
  · rw [mt.regs,h.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,h.name]
    exact ⟨by decide,by decide⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Resolved.followF (h : Resolved q i rs m x)
    (filter : Frame (Window 0x62a9c0 22) m x.ram)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  rcases h.routeF old uid filter with ⟨n,fail⟩ | ⟨n,j,lo,hi,selected⟩
  · refine ⟨n,(pathWalkS (k := k) base handler rd ks hm mt fail).weaken ?_⟩
    rintro t b ⟨_,seg,_,y,result,rel⟩
    exact ⟨seg,result.actual rel⟩
  have path := pathWalkS (k := k) base handler rd ks hm mt selected
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t b ⟨_,seg,mem,y,⟨pc,sel⟩,rel⟩
  obtain ⟨cost,cert⟩ := sel.editF pc lo hi (h.effect.tables old) h.exit
  refine ⟨cost,(pathWalkS (k := t) base handler seg.ready seg.kernel mem rel cert).weaken ?_⟩
  rintro l c ⟨_,last,_,z,out,same⟩
  exact ⟨seg.trans last,(out.actual same).before ⟨h.effect,filter⟩⟩

theorem Call.planF (h : Call q i rs m x) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  obtain ⟨n,_,pre⟩ := h.resolveS (k := k) mt handler inputs ks hm
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y,post,same⟩ := res.result
  have resolved := h.resolved mt word post
  obtain ⟨r,tail⟩ := resolved.followF (k := j) (h.filter mt post) old uid base handler res.ready
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2⟩⟩

theorem bodyF (q : Kind)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y q.number 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enter q (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planF (k := t) rel old entry.uid entry.ret b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.filter⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
