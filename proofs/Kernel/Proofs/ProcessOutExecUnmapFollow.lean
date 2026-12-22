import Kernel.Proofs.ProcessOutExecUnmapJournal
import Kernel.Proofs.ProcessOutExecMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.UserMap (UnmapCaller unmapCost active_cost active_root ReloadEvent
  ReturnedUnmap UnmapDone cr3Addr current_iff)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k n : Nat} {b c : PlatformState} {x : View} {s : Fin 16} {bp ret : Addr} {Q : View → Prop}

open Kernel.Proofs.Direct.ProcessOutside.Exec (BeforeMeta)
open Kernel.Proofs.Direct.ProcessOutside.Exec
open Kernel.Proofs.Direct.UserMap (reload_write trap_reload_step)
open scoped X86.Machine.Hardware

private theorem regular {o : StepObs} (h : Marked.Checked Unmap.kept w e sig k b c o) :
    BeforeMeta (Event w e sig) k b c o := by
  obtain ⟨⟨⟨⟨⟨⟨step,safe,fr⟩,ctrl⟩,mx⟩,skip⟩,rx,stores⟩,pc⟩ := h
  have tick : ScanLog.TrapTick UnmapJournal.kept w e sig k b c o :=
    ⟨⟨⟨⟨⟨step,safe,fr.mono fun _ hp => .inl hp⟩,ctrl⟩,mx⟩,skip⟩,rx,
      stores.imp_right fun st => st.mono fun _ hp => .inl hp⟩
  exact ⟨⟨.regular tick,fr.mono fun _ hp => .inr hp⟩,pc⟩

theorem follow (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Unmap.Cert n x Q) (mt : Direct.Matches x (view b)) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have plan := Marked.followTrap (k := k) (sig := sig) (Trap.handler he)
    h back seg (Unmap.stable h.world) proof mt
  apply (plan.map (Q := BeforeMeta (Event w e sig)) fun _ _ _ _ _ tick => regular tick).weaken
  rintro _ c ⟨hc,bc,sc,keep,data,cache,_,out⟩
  exact ⟨hc,bc,sc,keep,data,cache,out⟩

theorem selected (h : Trap.Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (proof : Unmap.Cert n x Q) (mt : Direct.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) n k b
      (fun _ c => Trap.Selected w e s c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  apply (follow (k := k) (sig := sig) he h.ready h.memory.trap h.seg proof mt).history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,y,q,mc⟩
  have pt := mt.mem.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.mem p (Direct.Inputs.tables hp)).trans ((tables y q p hp).trans (pt p hp).symm)
  have events := path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ hit => hit.1.1.event
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    ReloadEvent.memoryFrom events hc keep h.memory back,by rw [data.debugctl]; exact h.off⟩,
    keep,data,cache,y,q,mc⟩

theorem reloadOnce (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Direct.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) 1 k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Direct.Matches {x with pc := 0x2074ef} (view c)) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Direct.Matches x (view a))
    ⟨ready,back,seg,.refl _,.refl _,.refl _,mt⟩ ?_ ?_
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ blocked
    have hz := ha.raise (sig t)
    have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have ar : a.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) ma.regs).trans arg
    obtain ⟨c,o,edge,checked,hc,bc,kc,dc,cs,ss,mc,carry⟩ :=
      trap_reload_step ha ba (.refl (view a)) ip ar (keep.root.trans root) clear
    have caches : Trap.Caches a c :=
      ⟨fun h => cs.trans h,fun h => ss.trans h,fun _ h => ss.trans h⟩
    have out : Direct.Matches {x with pc := 0x2074ef} (view c) :=
      ⟨mc.pc,mc.regs.trans ma.regs,mc.flags.trans ma.flags,ma.mem.trans mc.ordinary.mem⟩
    have wr := reload_write ha ip ar (keep.root.trans root) clear edge checked
    exact ⟨c,o,edge,⟨⟨.reload wr,wr.frame.mono fun _ hp =>
      Direct.Inputs.stable ha.world (Direct.PrepCopy.Pipe.metaInput hp)⟩,by rw [ip]; decide⟩,
      ⟨hc,bc,sa.transfer cs ss,keep.trans kc,data.trans dc,cache.trans caches,out⟩,carry⟩
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have text : inText a.cpu.RIP := ip.symm ▸ Direct.Schedule.encoded_cr3.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have enter := Trap.Interruption.enter p
    have leave := Trap.Interruption.leave p
    have stableBytes := SlotModel.FaultDispatch.PrepCleanup.Physical.stable ha.world
    refine ⟨_,c,p.trip.detour
      ⟨⟨.regular ?_,enter.stable.mono fun _ hp => Direct.Inputs.stable ha.world (Direct.PrepCopy.Pipe.metaInput hp)⟩,
        by rw [ip]; decide⟩
      ⟨⟨.regular ?_,leave.stable.mono fun _ hp => Direct.Inputs.stable ha.world (Direct.PrepCopy.Pipe.metaInput hp)⟩,
        by rw [p.trip.delivery.rip]; decide⟩,
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView.ordinary⟩,p.consumes⟩
    · refine ⟨⟨⟨⟨enter.guarded stableBytes,⟨fun _ => text,ha.masked⟩⟩,enter.mxcsr⟩,?_⟩,?_,.inl enter⟩
      · unfold Registry.PC.skip; rw [ip]; decide
      · rw [ip]; decide
    · refine ⟨⟨⟨⟨leave.guarded stableBytes,FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩
      · unfold Registry.PC.skip; rw [p.trip.delivery.rip]; decide
      · rw [p.trip.delivery.rip]; decide

theorem reloadTrace (he : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Direct.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Direct.Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Direct.Schedule.Back x ret y ∧ Direct.Matches y (view c)) := by
  refine (reloadOnce (k := i) he ready back seg mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,ba,sa,ka,da,ca,ma⟩
  have last := Kernel.Proofs.ProcessOutExecUnmap.Kernel.Proofs.Registry.PC.UnmapJournal.Checked.Schedule.ret_block (x := {x with pc := 0x2074ef})
    (ProcessFiles.Ordinary.markOther _ _ Direct.Schedule.ip2074ef rfl Registry.PC.Mx.unchanged rfl) rfl sp rd low
  have run := follow (k := k) (sig := sig) he ha ba sa last ma
  refine run.weaken ?_
  rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,post,mc⟩
  exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,y,
    ⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

theorem unmapTrace (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : Trap.Segments b) (mt : Direct.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (root : Direct.UserMap.current x.ram s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) (unmapCost x.ram s) i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, UnmapDone s bp ret x y ∧ Direct.Matches y (view c)) := by
  have first := follow (k := i) (sig := sig) he ready back seg
    (Kernel.Proofs.ProcessOutExecUnmap.Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.UserMap.user_unmap_all h) mt
  by_cases same : Direct.UserMap.current x.ram s = true
  · rw [unmapCost,ite_eq_left same]
    rw [ite_eq_left same] at first
    refine first.bind (m := 2) ?_
    rintro k a ⟨ha,ba,sa,ka,da,ca,y,p,ma⟩
    have sp := p.sp.trans (ite_eq_left same)
    have area : Inside Direct.Inputs y.regs[4] 8 := sp.symm ▸ h.returnWord
    have rd : memLoad y.ram y.regs[4] 64 = ret := sp.symm ▸ p.fetch
    refine (reloadTrace (i := k) he ha ba sa ma (p.pc.trans (ite_eq_left same))
      (p.root same) (ka.root.trans (root same)) area rd h.target).weaken ?_
    rintro _ c ⟨hc,bc,sc,kc,dc,cc,z,r,mc⟩
    exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,z,p.returned same r,mc⟩
  · rw [unmapCost,ite_eq_right same]
    rw [ite_eq_right same] at first
    refine first.weaken ?_
    rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,p,mc⟩
    exact ⟨hc,bc,sc,kc,dc,cc,y,p.done same,mc⟩

theorem unmapSelected {i : Fin 16} (sel : Trap.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (h : UnmapCaller s bp ret (view b))
    (root : Direct.UserMap.current b.cpu.external s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) (unmapCost b.cpu.external s) k b
      (fun j c => Trap.Selected w e i c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  have plan := unmapTrace (i := k) (sig := sig) he
    sel.ready sel.memory.trap sel.seg (.refl _) h root
  refine plan.history.weaken ?_
  rintro j c ⟨path,_,hc,back,sc,kept,data,cache,y,p,mt⟩
  have events := path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ hit => hit.1.1.event
  have ist : Frame Trap.Ist b.cpu.external c.cpu.external :=
    path.fold (fun _ a => Frame Trap.Ist b.cpu.external a.cpu.external) (.refl _)
      fun _ _ _ _ old _ tick => old.trans (tick.1.1.frame.mono fun _ hp => .inr hp)
  have post := p.live h mt
  exact ⟨⟨hc,sc,sel.system.transfer kept.regs,post.image h sel.image hc.tables.installed,
    kept.root.trans sel.root,ReloadEvent.memoryFrom events hc kept sel.memory back,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,cache,events,post,ist⟩

theorem unmapCall {i : Fin 16} (sel : Trap.Selected w e i b)
    (he : EnvValid c6iMetalLayout e)
    (mt : Direct.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) (if i = s then 131099 else 131096) k b
      (fun j c => Trap.Selected w e i c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  rw [← active_cost cur s,← h.cost_eq mt]
  exact unmapSelected sel he (h.matches mt) fun hit =>
    active_root sel.root cur (s := s) ((h.current_eq mt) ▸ hit)

theorem unmapPlan {a : Addr} {i : Fin 16} (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (field : s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (BeforeMeta (Event w e sig)) (2 + if s = i then 131099 else 131096) k b
      (fun _ c => Unmapped w e s i a b c) := by
  have cert := Kernel.Proofs.ProcessOutExecUnmap.Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_call
    (x := view b) (i := i) pc sp ha bx
  have plan := selected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables ha
  refine plan.bind (m := if s = i then 131099 else 131096) ?_
  rintro j c ⟨after,_,data,cache,y,call,mt⟩
  have arg := call.caller ha paging (sel.image.slots i) (fun hit => field ((current_iff cur i).mp hit))
  have unmap := unmapCall (sig := sig) (k := j) after he mt arg
    (call.slotWord ha cur)
  apply unmap.weaken
  rintro _ d ⟨sc,_,data',cache',r⟩
  exact Unmapped.returned ha call mt data cache sc data' cache' r.post

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec
