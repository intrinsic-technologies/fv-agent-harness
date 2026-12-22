import Kernel.Proofs.PrepCleanupFollowRich
import Kernel.Proofs.PrepCleanupUnmapCerts
import Kernel.Proofs.AssemblySliceCostUnmap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Registry.PC.Journal (kept_input)
open Kernel.Proofs.Direct.UserMap (UnmapCaller current unmapCost active_cost active_root ReloadEvent
  ReturnedUnmap UnmapDone trap_reload_step reload_issue)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def UnmapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState) :
    Check := fun k a c o => Direct.UserMap.CheckedUnmap.Step w e sig model k a c o ∧
  Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external ∧
  RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ Registry.PC.skip a

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k : Nat} {model b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {bp ret : Addr}

theorem UnmapTick.ofRich {a : PlatformState} (h : RichStep w e sig k a c o) :
    UnmapTick w e sig model k a c o :=
  ⟨Direct.UserMap.CheckedUnmap.trap h.1.1.1 h.1.1.2,h.1.2.1,h.1.2.2,h.2⟩

theorem richOnce (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Trap.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (UnmapTick w e sig model) 1 i b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Trap.Matches {x with pc := 0x2074ef} (view c)) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Trap.Matches x (view a))
    ⟨ready,back,seg,.refl _,.refl _,.refl _,mt⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ blocked
    have hz := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have ar : a.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) ma.regs).trans arg
    obtain ⟨c,o,edge,checked,hc,bc,kc,dc,cs,ss,mc,carry⟩ :=
      trap_reload_step ha ba ma pc arg (keep.root.trans root) clear
    have caches : Trap.Caches a c :=
      ⟨fun h => cs.trans h,fun h => ss.trans h,fun _ h => ss.trans h⟩
    have frame : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
      fun p hp => ((ma.mem p (.inl (kept_input hp))).trans (mc.mem p (.inl (kept_input hp))).symm).symm
    let z := raiseSignal (sig k) a
    have ipZ : z.cpu.RIP = 0x2074ec := (congrArg View.pc (view_raise (sig k) a)).trans ip
    have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s :=
      (congrArg (fun v : View => v.regs[7]) (view_raise (sig k) a)).trans ar
    have rootZ := (SlotModel.Kept.raise a (sig k)).root.trans (keep.root.trans root)
    have issue := reload_issue hz clear ipZ argZ rootZ
    have before : RunMac.BeforeStore e z := by
      first
      | exact SlotModel.LoaderBoundary.beforeStore issue NicExec.SafeJournal.nil
      | exact issue.beforeStore NicExec.SafeJournal.nil
    have skip : Registry.PC.skip a := fun h => absurd (ip.symm.trans h) (by decide)
    exact ⟨c,o,edge,⟨Direct.UserMap.CheckedUnmap.write ha ip ar (keep.root.trans root) clear edge
        checked,frame,before,skip⟩,
      ⟨hc,bc,sa.transfer cs ss,keep.trans kc,data.trans dc,cache.trans caches,mc⟩,carry⟩
  · rintro k a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have text : inText a.cpu.RIP := ip.symm ▸ Direct.Schedule.encoded_cr3.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have skipA : Registry.PC.skip a := fun h => absurd (ip.symm.trans h) (by decide)
    have skipD : Registry.PC.skip d := fun h => absurd (p.trip.delivery.rip.symm.trans h) (by decide)
    exact ⟨_,c,p.trip.detour
      ⟨Direct.UserMap.CheckedUnmap.trap (.inl (.enter p)) ⟨fun _ => text,ha.masked⟩,
        pauseKept (.enter p),(Trap.Interruption.enter p).beforeStore,skipA⟩
      ⟨Direct.UserMap.CheckedUnmap.trap (.inl (.leave p)) (FaultDispatch.Journal.mid p),
        pauseKept (.leave p),(Trap.Interruption.leave p).beforeStore,skipD⟩,
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView⟩,p.consumes⟩

registry_journal Schedule.ret_block

theorem richReload (he : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Trap.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Direct.Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (UnmapTick w e sig model) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Direct.Schedule.Back x ret y ∧ Trap.Matches y (view c)) := by
  refine (richOnce (i := i) (model := model) he ready back seg mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,ba,sa,ka,da,ca,ma⟩
  have last := Registry.PC.Journal.Checked.Schedule.ret_block (x := {x with pc := 0x2074ef})
    (Registry.PC.Mx.mark _ _ Direct.Schedule.ip2074ef rfl Registry.PC.Mx.unchanged) rfl sp rd low
  have run := followRich (k := k) (sig := sig) he ha ba sa last ma
  refine (run.map (Q := UnmapTick w e sig model) (fun _ _ _ _ _ p => UnmapTick.ofRich p)).weaken ?_
  rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,post,mc⟩
  exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,y,
    ⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

theorem richUnmap (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : Trap.Segments b) (mt : Trap.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (root : Direct.UserMap.current x.ram s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (UnmapTick w e sig model) (unmapCost x.ram s) i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, UnmapDone s bp ret x y ∧ Trap.Matches y (view c)) := by
  have run := followRich (k := i) (sig := sig) he ready back seg
    (Registry.PC.Journal.Checked.SlotModel.UserMap.user_unmap_all h) mt
  have first := run.map (Q := UnmapTick w e sig model) fun _ _ _ _ _ p => UnmapTick.ofRich p
  by_cases same : Direct.UserMap.current x.ram s = true
  · rw [unmapCost,ite_eq_left same]
    rw [ite_eq_left same] at first
    refine first.bind (m := 2) ?_
    rintro k a ⟨ha,ba,sa,ka,da,ca,y,p,ma⟩
    have sp := p.sp.trans (ite_eq_left same)
    have area : Inside Direct.Inputs y.regs[4] 8 := sp.symm ▸ h.returnWord
    have rd : memLoad y.ram y.regs[4] 64 = ret := sp.symm ▸ p.fetch
    refine (richReload (i := k) (model := model) he ha ba sa ma (p.pc.trans (ite_eq_left same))
      (p.root same) (ka.root.trans (root same)) area rd h.target).weaken ?_
    rintro _ c ⟨hc,bc,sc,kc,dc,cc,z,r,mc⟩
    exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,z,p.returned same r,mc⟩
  · rw [unmapCost,ite_eq_right same]
    rw [ite_eq_right same] at first
    refine first.weaken ?_
    rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,p,mc⟩
    exact ⟨hc,bc,sc,kc,dc,cc,y,p.done same,mc⟩

theorem richCheckedUnmap {i : Fin 16} (sel : Trap.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (h : UnmapCaller s bp ret (view b))
    (root : Direct.UserMap.current b.cpu.external s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (UnmapTick w e sig model) (unmapCost b.cpu.external s) k b
      (fun j c => Trap.Selected w e i c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  have plan := richUnmap (i := k) (sig := sig) (model := model) he
    sel.ready sel.memory.trap sel.seg (.refl _) h root
  refine plan.history.weaken ?_
  rintro j c ⟨path,_,hc,back,sc,kept,data,cache,y,p,mt⟩
  have events := path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ hit => hit.1.1
  have post := p.live h mt.ordinary
  exact ⟨⟨hc,sc,sel.system.transfer kept.regs,post.image h sel.image hc.tables.installed,
    kept.root.trans sel.root,ReloadEvent.memoryFrom events hc kept sel.memory back,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,cache,events,post,p.ist h mt⟩

theorem richCheckedUnmapCall {i : Fin 16} (sel : Trap.Selected w e i b)
    (he : EnvValid c6iMetalLayout e)
    (mt : Trap.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Resume.PlanCost e sig (UnmapTick w e sig model) (if i = s then 131099 else 131096) k b
      (fun j c => Trap.Selected w e i c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  rw [← active_cost cur s,← h.cost_eq mt.ordinary]
  exact richCheckedUnmap sel he (h.matches mt.ordinary) fun hit =>
    active_root sel.root cur (s := s) ((h.current_eq mt.ordinary) ▸ hit)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
