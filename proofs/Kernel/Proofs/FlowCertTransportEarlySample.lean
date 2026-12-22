import Kernel.Proofs.FlowCertTransportEarlyResponse
import Kernel.Proofs.ColdGuardPagingNicPollPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin NicAdmin.Probe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {pc : Addr} {op : Form}

def OutsideEntry (pc : Addr) : Prop :=
  pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ pc ≠ FsRun.lm.rxCopyEntryPc

theorem Kept.detour {P : Check} {a d c : PlatformState} {o r : StepObs}
    (pre : Live.Ready w e a) (trip : Nmi.LiveRoundTrip w e sig i a d c o r)
    (no : OutsideEntry a.cpu.RIP)
    (en : P i a d o) (lv : P (i+1) d c r) :
    Resume.Detour e sig (Kept P) i a (i+2) c := by
  obtain ⟨left,right⟩ := liveFrames pre.cpu.world pre.precise trip
  have mid : OutsideEntry d.cpu.RIP := by
    rw [trip.trip.delivery.rip]
    unfold OutsideEntry
    decide
  exact trip.trip.detour ⟨⟨en,no.1⟩,no.2,left⟩ ⟨⟨lv,mid.1⟩,mid.2,right⟩

theorem loadPlan (site : LoadSite pc op) (he : EnvValid c6iMetalLayout e)
    (pre : Live.Ready w e b) (backed : FlowCert.DmaBacked b.cpu.external)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b))
    (no : OutsideEntry pc) :
    Resume.PlanCost e sig (Kept (LoadCheck w e sig)) 1 i b (LoadResult w e sig pc op i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ FlowCert.DmaBacked a.cpu.external ∧
      Span e sig (Paused w e sig) i b k a ∧ Matches (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨pre,backed,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,wit⟩ := site.measure ha ba (mt.pc.trans ip) (site.stable mt guard).1 clear
    have here : a.cpu.RIP = pc := mt.pc.trans ip
    have atSite : OutsideEntry a.cpu.RIP := here.symm ▸ no
    have step : LoadCheck w e sig k a c o := .inr ⟨pc,op,wit⟩
    exact ⟨c,o,wit.edge,⟨⟨step,atSite.1⟩,atSite.2,
      step.registryFrame.mono fun _ hp => BudgetBytes.nic hp ha.cpu.world⟩,
      ⟨wit.after,wit.backedAfter,fr.trans wit.frame,
      k,a,o,rfl,path,mt,fr,wit⟩,wit.carries⟩
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ go
    have here : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ site.bytes.1) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Paused w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha trip) (.leave trip)
    have q := det.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ p => p.quiet)
    have checked := Kept.detour (P := LoadCheck w e sig) ha trip (here.symm ▸ no)
      (.inl (.enter ha trip)) (.inl (.leave trip))
    exact ⟨_,c,checked,⟨ha.resume trip,
      NicExec.dmaThrough q.span ha.dma ba,path.trans det.span,mt.trans (Live.resumeMatches trip),
      fr.trans trip.trip.restore.frame⟩,trip.consumes⟩

variable {q : Probe}

theorem fixed_loadKept {code : List UInt8} {len bits : Nat} {dst : BitVec 5}
    {disp : BitVec 32} {addr : Addr}
    (site : LoadSite pc (load code len bits dst (.abs none 0 disp)))
    (hd : disp.signExtend 64 = addr) (safe : Inside FlowCert.Dma addr (bits/8))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : OutsideEntry pc) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + BitVec.ofNat 64 len) dst i b j c ∧
      ∃ m : Ram, (view c).reg dst = (memLoad m addr bits).setWidth 64 ∧
        (memLoad m 0x1600000 16 = q.id → c.nic.dev = q.phase.device) ∧
        (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device ∧
          NicBar.Response m q.id.toNat q.off q.value)) := by
  have guard : Inside FlowCert.Dma (disp.signExtend 64) (bits/8) := hd.symm ▸ safe
  have path := loadPlan (sig := sig) (i := i) site he h.toReady h.dmaBacked ip guard no
  refine (path.map (Q := Kept (ReadCheck w e sig)) (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inl chk.logged.1))))).weaken ?_
  intro j c out
  have fields := StringStep.load out (fun _ _ => rfl)
  obtain ⟨k,x,obs,rfl,pauses,mt,_,wit⟩ := out.last
  obtain ⟨pre,fwd,hist⟩ := act.quiet_span (pauses.map (fun _ _ _ _ _ irq => irq.quiet))
  obtain ⟨post,hit,keep,silent⟩ := pre.sample wit
  have rip : c.cpu.RIP = pc + BitVec.ofNat 64 len :=
    wit.result.pc.trans (congrArg (fun ip : Addr => ip + BitVec.ofNat 64 len) wit.ip)
  have regs : (view c).regs = (view x).put dst
      ((memLoad x.cpu.external (disp.signExtend 64) bits).setWidth 64) := wit.result.regs
  rw [hd,View.put,mt.regs] at regs
  refine ⟨fields,⟨ready_load h out,rip,?_,post,out.frame,hist.snoc wit.edge silent,
    (act.bootSpan (pauses.map (fun _ _ _ _ _ irq => irq.quiet))).snoc wit.edge (pre.bootSample wit)⟩,
    x.cpu.external,?_,hit,fun done => ⟨keep (fwd done),pre.poll.done (fwd done)⟩⟩
  · change KeepsRegs [dst.toNat] (view b).regs (view c).regs
    rw [regs]
    intro r hr different
    simp at different
    simp [Ne.symm different]
  · rw [View.reg,regs]
    simp

theorem id_loadKept (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : OutsideEntry pc) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 8) 0 i b j c ∧
      (c.cpu.GPR[0].setWidth 16 = q.id → c.nic.dev = q.phase.device)) := by
  refine (fixed_loadKept (i := i) (sig := sig) site (addr := 0x1600000) (by decide)
    marker_inside he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,hit,_⟩
  refine ⟨fields,out,fun eq => hit ?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = q.id at eq
  rw [reg] at eq
  simpa using eq

theorem offset_loadKept (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : OutsideEntry pc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 8) 0 i b j c ∧ c.nic.dev = q.phase.device ∧
      c.cpu.GPR[0].setWidth 16 = BitVec.ofNat 16 q.off) := by
  have safe : Inside FlowCert.Dma 0x1600002 2 := response_inside.sub 2 2 (by decide)
  refine (fixed_loadKept (i := i) (sig := sig) site (addr := 0x1600002) (by decide)
    safe he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨fields,out,dev,?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = _
  rw [reg,reply.loads.2.1]
  simp

theorem data_loadKept {r : BitVec 3} (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : OutsideEntry pc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 7) (gprNumber 0 0 r) i b j c ∧ c.nic.dev = q.phase.device ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  have safe : Inside FlowCert.Dma 0x1600004 4 := response_inside.sub 4 4 (by decide)
  refine (fixed_loadKept (i := i) (sig := sig) site (addr := 0x1600004) (by decide)
    safe he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨fields,out,dev,?_⟩
  rw [reg,reply.loads.2.2]
  simp

variable {n : Nat} {next hit retry : Addr} {tag : Fin 32}

theorem compareKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (cert : Guard n (view b)
      (LoaderBoundary.KeepsDirection (view b) (Branch next (view b)))) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) n i b
      (fun j c => StringStep b c ∧ Compared w e sig q next i b j c) := by
  have path := guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken ?_
  rintro j c ⟨span,_,second,live,y,done,mt,fr⟩
  rw [done.ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.logged.1.1)
  obtain ⟨post,keep,hist⟩ := act.quiet_span quiet
  have boot : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable h.cpu.world (Direct.Inputs.tables hp)
  exact ⟨second,ready_quiet h live quiet boot,mt.pc.trans done.pc,mt.regs.trans done.regs,
    post,fr,hist,act.bootSpan quiet,keep⟩

theorem test_idKept {pc : Addr} (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (cert : ∀ {x : View}, x.pc = pc+8 → Guard 2 x
      (LoaderBoundary.KeepsDirection x (Branch (route x tag hit retry) x)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : OutsideEntry pc)
    (other : tag.val ≠ 0) (id : b.cpu.GPR[tag.val].setWidth 16 = q.id) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ Tested w e sig q hit retry i b j c) := by
  refine (id_loadKept (i := i) (sig := sig) site he h act ip no).bind (m := 2) ?_
  rintro k a ⟨first,rd,matched⟩
  refine (compareKept (sig := sig) (i := k) he rd.ready rd.active (cert (x := view a) rd.pc)).weaken ?_
  rintro j c ⟨second,cmp⟩
  refine ⟨first.trans second,cmp.ready,?_,by rw [cmp.regs]; exact rd.regs,cmp.active,
    rd.frame.trans cmp.frame,rd.silent.trans cmp.silent,rd.boot.trans cmp.boot⟩
  have same : a.cpu.GPR[tag.val] = b.cpu.GPR[tag.val] :=
    rd.regs tag.val tag.isLt (show tag.val ∉ [0] by simp [other])
  have branch := cmp.pc
  unfold route view at branch
  dsimp only at branch
  rw [same,id] at branch
  split at branch
  · rename_i yes
    exact .inl ⟨branch,cmp.keep (matched yes)⟩
  · exact .inr branch

theorem check_offsetKept (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (cert : ∀ {x : View}, x.pc = pc+8 → x.regs[0].setWidth 16 = BitVec.ofNat 16 q.off →
      Guard n x (LoaderBoundary.KeepsDirection x
        (fun y => y.pc = next ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : OutsideEntry pc)
    (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) (1+n) i b
      (fun j c => StringStep b c ∧ Read w e sig q next i b j c) := by
  refine (offset_loadKept (i := i) (sig := sig) site he h act ip no done).bind (m := n) ?_
  rintro k a ⟨first,rd,dev,num⟩
  have path := guarded (sig := sig) (i := k) he rd.ready.toReady
    (cert (x := view a) rd.pc num)
  refine (path.history.map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken ?_
  rintro j c ⟨span,_,second,live,y,⟨atData,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.logged.1.1)
  obtain ⟨post,keep,hist⟩ := rd.active.quiet_span quiet
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable h.cpu.world (Direct.Inputs.tables hp)
  refine ⟨first.trans second,ready_quiet rd.ready live quiet boot,mt.pc.trans atData,?_,
    post,keep dev,rd.frame.trans fr,rd.silent.trans hist,rd.boot.trans (rd.active.bootSpan quiet)⟩
  change KeepsRegs [0,1] (view b).regs (view c).regs
  rw [mt.regs]
  refine (rd.regs.mono ?_).trans (regs.mono ?_)
  · change ∀ r ∈ [0], r ∈ [0,1]
    simp
  · simp

theorem finish_readKept {r : BitVec 3} {k : Nat} {a : PlatformState}
    (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (no : OutsideEntry pc) (dest : (gprNumber 0 0 r).toNat ∈ [0,1]) (he : EnvValid c6iMetalLayout e)
    (pre : Read w e sig q pc i b k a) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 1 k a (fun j c =>
      StringStep a c ∧ Read w e sig q (pc+7) i b j c ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  refine (data_loadKept (sig := sig) (i := k) site he pre.ready pre.active pre.pc no pre.done).weaken ?_
  rintro j c ⟨fields,rd,done,value⟩
  refine ⟨fields,⟨rd.ready,rd.pc,pre.regs.trans (rd.regs.mono ?_),rd.active,done,
    pre.frame.trans rd.frame,pre.silent.trans rd.silent,pre.boot.trans rd.boot⟩,value⟩
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact dest

variable {s : Addr} {t : RetryLayout}

theorem clock_planKept {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (act : q.Active b) (hi : s.toNat+24 ≤ 0x123fff8)
    (cert : Guard n (view b) (LoaderBoundary.KeepsDirection (view b) Q))
    (stack : ∀ y, Q y → Frame (fun p => ¬ Window s.toNat 24 p) b.cpu.external y.ram) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) n i b (fun j c =>
      StringStep b c ∧ ClockSpan w e sig q s i b j c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken ?_
  rintro j c ⟨span,_,fields,live,y,done,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.logged.1.1)
  obtain ⟨post,_,hist⟩ := act.quiet_span quiet
  have first : Frame (ClockKept w s) b.cpu.external y.ram :=
    (stack y done).mono fun _ hp => hp.2
  have kept := first.trans (fr.mono fun _ hp => hp.1)
  have boot : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine kept.mono fun p hp => ⟨Inputs.stable h.cpu.world (Direct.Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  exact ⟨fields,⟨ready_quiet h live quiet boot,post,kept,hist,act.bootSpan quiet⟩,y,done,mt⟩

theorem retry_planKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (hi : s.toNat+24 ≤ 0x123fff8)
    (cert : Guard n (view b) (LoaderBoundary.KeepsDirection (view b) (Timed t s (view b))))
    (again : ∀ {x : View}, x.pc = t.check → Guard 2 x
      (LoaderBoundary.KeepsDirection x (Branch (t.target x.regs) x)))
    (exhausted : ∀ {x : View}, x.pc = t.exhausted → Guard 1 x
      (LoaderBoundary.KeepsDirection x (Branch t.stop x))) :
    Resume.Plan e sig (Kept (ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Retried w e sig q s t i b j c) := by
  refine (clock_planKept (sig := sig) (i := i) he h act hi cert (fun _ done => done.frame)).plan.bind ?_
  rintro k a ⟨first,pre,y,out,mt⟩
  have regs : a.cpu.GPR = y.regs := mt.regs
  rcases out.path with stop | check
  · exact .here ⟨first,pre,by rw [regs]; exact out.regs,
      .inl ⟨mt.pc.trans stop,by rw [regs]; exact out.fail⟩⟩
  have test := again (x := view a) (mt.pc.trans check)
  refine (compareKept (i := k) (sig := sig) he pre.ready pre.active test).plan.bind ?_
  rintro j c ⟨second,cmp⟩
  have same := cmp.regs.trans regs
  have dest : c.cpu.RIP = t.target a.cpu.GPR := cmp.pc
  rw [regs,RetryLayout.target] at dest
  split at dest
  · rename_i ok
    exact .here ⟨first.trans second,pre.branch cmp,by rw [same]; exact out.regs,
      .inr ⟨dest,by rw [same]; exact out.decreases ok⟩⟩
  · refine (compareKept (i := j) (sig := sig) he cmp.ready cmp.active
      (exhausted (x := view c) dest)).plan.weaken ?_
    rintro l d ⟨third,jump⟩
    have finalRegs := jump.regs.trans same
    exact ⟨(first.trans second).trans third,(pre.branch cmp).branch jump,
      by rw [finalRegs]; exact out.regs,
      .inl ⟨jump.pc,by rw [finalRegs]; exact out.fail⟩⟩

end Kernel.Proofs.Direct.NetRun.Early
