import Kernel.Proofs.RunGuardPhysicalUnmapEvent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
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

theorem follow (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : UnmapJournal.Cert n x Q) (mt : Direct.Matches x (view b)) :
    Resume.PlanCost e sig (Event w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have plan := ScanLog.followTrap (k := k) (sig := sig) (Trap.handler he)
    h back seg (stable h.world) (ScanLog.otherSites proof) mt
  apply (plan.map (Q := Event w e sig) fun _ _ _ _ _ tick => .regular tick).weaken
  rintro _ c ⟨hc,bc,sc,keep,data,cache,_,out⟩
  exact ⟨hc,bc,sc,keep,data,cache,out⟩

theorem selected (h : Trap.Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (proof : UnmapJournal.Cert n x Q) (mt : Direct.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (Event w e sig) n k b
      (fun _ c => Trap.Selected w e s c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  apply (follow (k := k) (sig := sig) he h.ready h.memory.trap h.seg proof mt).history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,y,q,mc⟩
  have pt := mt.mem.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.mem p (Direct.Inputs.tables hp)).trans ((tables y q p hp).trans (pt p hp).symm)
  have events := path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ hit => hit.event
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    ReloadEvent.memoryFrom events hc keep h.memory back,by rw [data.debugctl]; exact h.off⟩,
    keep,data,cache,y,q,mc⟩

theorem reloadTrace (he : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Direct.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Direct.Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Event w e sig) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Direct.Schedule.Back x ret y ∧ Direct.Matches y (view c)) := by
  refine (reloadOnce (k := i) he ready back seg mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,ba,sa,ka,da,ca,ma⟩
  have last := UnmapJournal.Checked.Schedule.ret_block (x := {x with pc := 0x2074ef})
    (Registry.PC.Avoid.markOther _ _ Direct.Schedule.ip2074ef rfl Registry.PC.Mx.unchanged rfl) rfl sp rd low
  have run := follow (k := k) (sig := sig) he ha ba sa last ma
  refine run.weaken ?_
  rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,post,mc⟩
  exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,y,
    ⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

theorem unmapTrace (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : Trap.Segments b) (mt : Direct.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (root : Direct.UserMap.current x.ram s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (Event w e sig) (unmapCost x.ram s) i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, UnmapDone s bp ret x y ∧ Direct.Matches y (view c)) := by
  have first := follow (k := i) (sig := sig) he ready back seg
    (UnmapJournal.Checked.SlotModel.UserMap.user_unmap_all h) mt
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
    Resume.PlanCost e sig (Event w e sig) (unmapCost b.cpu.external s) k b
      (fun j c => Trap.Selected w e i c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  have plan := unmapTrace (i := k) (sig := sig) he
    sel.ready sel.memory.trap sel.seg (.refl _) h root
  refine plan.history.weaken ?_
  rintro j c ⟨path,_,hc,back,sc,kept,data,cache,y,p,mt⟩
  have events := path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ hit => hit.event
  have ist : Frame Trap.Ist b.cpu.external c.cpu.external :=
    path.fold (fun _ a => Frame Trap.Ist b.cpu.external a.cpu.external) (.refl _)
      fun _ _ _ _ old _ tick => old.trans (tick.frame.mono fun _ hp => .inr hp)
  have post := p.live h mt
  exact ⟨⟨hc,sc,sel.system.transfer kept.regs,post.image h sel.image hc.tables.installed,
    kept.root.trans sel.root,ReloadEvent.memoryFrom events hc kept sel.memory back,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,cache,events,post,ist⟩

theorem unmapCall {i : Fin 16} (sel : Trap.Selected w e i b)
    (he : EnvValid c6iMetalLayout e)
    (mt : Direct.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Resume.PlanCost e sig (Event w e sig) (if i = s then 131099 else 131096) k b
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
    Resume.PlanCost e sig (Event w e sig) (2 + if s = i then 131099 else 131096) k b
      (fun _ c => Unmapped w e s i a b c) := by
  have cert := UnmapJournal.Checked.SlotModel.FaultDispatch.exit_call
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

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
