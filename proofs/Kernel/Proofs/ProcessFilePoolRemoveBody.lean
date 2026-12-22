import Kernel.Proofs.ProcessFilePoolRemoveWalk

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr field field_load lm)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
  renaming enter → enterRead
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable {q : Kind} {m : Ram} {rs : Regs}

theorem Resolved.followLive (h : Resolved q i rs m x) (put : InodePutIntact)
    (filter : Frame (Window 0x62a9c0 22) m x.ram)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig FileStep cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ LiveAtEnd e sig k a l c) := by
  rcases h.routeOutside old uid filter with ⟨n,fail⟩ | ⟨n,j,lo,hi,_,selected⟩
  · refine ⟨n,(readLive (k := k) base handler rd ks hm mt fail).weaken ?_⟩
    rintro t b ⟨_,seg,_,frames,y,result,rel⟩
    exact ⟨seg,result.actual rel,fun u _ => frames u⟩
  have path := readLive (k := k) base handler rd ks hm mt selected
  suffices ∃ r, Resume.PlanCost e sig FileStep (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ LiveAtEnd e sig k a l c) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t b ⟨_,seg,mem,frames,y,⟨pc,sel⟩,rel⟩
  obtain ⟨P,cost,scope,cert⟩ :=
    Kernel.Proofs.FilePoolRemove.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.editPayload
      sel put pc lo hi (h.effect.tables old) h.exit
  refine ⟨cost,(walkLive (k := t) scope base handler seg.ready seg.kernel mem rel cert).weaken ?_⟩
  rintro l c ⟨_,last,_,edits,z,⟨out,protect⟩,same⟩
  refine ⟨seg.trans last,(out.actual same).before ⟨h.effect,filter⟩,?_⟩
  intro u pos
  exact (frames u).trans (edits u (protect u (presentView same u pos)))

theorem Call.planLive (h : Call q i rs m x) (resolve : ResolvePrefix) (put : InodePutIntact)
    (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig FileStep cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ LiveAtEnd e sig k a l c) := by
  obtain ⟨n,_,pre⟩ := h.resolveLive (k := k) resolve mt handler inputs ks hm
  suffices ∃ r, Resume.PlanCost e sig FileStep (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ LiveAtEnd e sig k a l c) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  rintro j b ⟨res,first⟩
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y,post,same⟩ := res.result
  have resolved := h.resolved mt word post
  obtain ⟨r,tail⟩ := resolved.followLive (k := j) put (h.filter mt post) old uid base handler res.ready
    res.kernel res.memory same
  refine ⟨r,tail.weaken ?_⟩
  rintro _ _ ⟨rest,out,frames⟩
  exact ⟨seg.trans rest,out,fun u pos => (first u).trans (frames u pos)⟩

theorem bodyLive (resolve : ResolvePrefix) (put : InodePutIntact) (q : Kind)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y q.number 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig FileStep cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        LiveAtEnd e sig l h t c) := by
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := readLive (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enterRead q (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig FileStep (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        LiveAtEnd e sig l h t c) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,firstFrames,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planLive (k := t) resolve put rel old entry.uid entry.ret b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,frames⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,
    fun inode pos => (firstFrames inode).trans (frames inode pos)⟩

theorem runLive (resolve : ResolvePrefix) (put : InodePutIntact) (q : Kind)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y q.number 0x200cae x)
    (mt : Matches x (view h)) (rd : SlotModel.Ready w e h) (kc : KernelState h)
    (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig FileStep cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        LiveAtEnd e sig l h t c) := by
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  case neg =>
    have allowed := FamilyFiles.allowedEntry src ent fresh hd mt cap
    exact bodyLive resolve put q src call pre ent hist fresh hd mt allowed rd kc hm
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have proc : (view h).regs[7] = entryAddr i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have word := hd.word
  rw [sp] at word
  have ret : memLoad (view h).ram 0x123ff18 64 = 0x200cae :=
    (mt.mem.load (by direct_bounds)).trans word
  have zero : memLoad (view h).ram (fieldAddr i 708) 32 = 0 := by
    have inp := SlotModel.ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
    rw [mt.mem.load (n := 32) inp,hd.mem,
      fresh.afterPush.frame.load (n := 32)
        (SlotModel.ProcessRun.call_outside_field i (off := 708) (by decide) (by decide))]
    exact (ent.frame.load inp).trans ((field_load _ i (off := 708) (by decide)).trans
      (congrArg UInt32.toBitVec cap))
  have cert := refusedCert q (view h).flags proc (by rw [mt.regs]; exact sp) ret zero
  have handler : KernelHandler w e sig := kernelHandler call.env
  have plan := readLive (k := l) b handler rd kc hm (.refl _)
    (AvoidCert.atPc pc cert)
  refine ⟨4,by decide,plan.weaken ?_⟩
  rintro _ c ⟨_,seg,_,frames,z,post,rel⟩
  have result := (post.result (by decide) (PathEffect.inputs (Frame.refl _))).actual rel
  exact ⟨result.endAt seg,result.value,fun u _ => frames u⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
