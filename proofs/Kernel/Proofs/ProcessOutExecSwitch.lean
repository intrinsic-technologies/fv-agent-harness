import Kernel.Proofs.ProcessOutExecUnmapFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec.Switch
open RunGuardCold (ParkSwitchTick)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel
open SlotModel.FaultDispatch.PrepCleanup (RootRich pauseRoot)
open Registry.PC.Journal (kept_input)
open Direct.Schedule (TrapSwitchCheck TrapSwitchRet TrapSwitchReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {ret : Addr} {o : StepObs}

theorem parkSwitchOne {R : Resume.Post} {n : Nat} (handler : Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b)
    (rx : ProcessFiles.Before b.cpu.RIP)
    (step : ∀ {k a}, n ≤ k → Span e sig (Trap.Interruption w e sig) n b k a →
      SlotModel.Ready w e a → UserRun.TrapBacked a.cpu.external → Trap.Segments a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Trap.Caches b a → Trap.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ TrapSwitchCheck w e sig i k a c o ∧
        Frame (Resume.StableByte w) a.cpu.external c.cpu.external ∧
        storesAt e (raiseSignal (sig k) a) = [] ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (ProcessFiles.WithBefore (ParkSwitchTick w e sig i)) 1 n b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Trap.Interruption w e sig) n b k a ∧ SlotModel.Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧ SlotModel.Kept b a ∧ SlotModel.DataKept b a ∧
        Trap.Caches b a ∧ Trap.Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    obtain ⟨c,o,edge,hp,stable,empty,post,carry⟩ := step le path ha ba sa kept data cache mt hf
      (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have frame : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
      stable.mono fun _ hit => Direct.Inputs.stable ha.world (kept_input hit)
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      RunMac.BeforeStore.high hp.replays fun _ _ mem => by rw [empty] at mem; cases mem
    refine ⟨c,o,edge,⟨⟨⟨⟨⟨hp,fun _ => ip.symm ▸ text,ha.masked⟩,frame,before⟩,
      fun eq => no (ip.symm.trans eq)⟩,fun eq => rx.1 (ip.symm.trans eq),stable,?_⟩,ip.symm ▸ rx⟩,post,carry⟩
    intro p v mem
    rw [empty] at mem
    contradiction
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    exact ⟨_,c,p.trip.detour
      ⟨ParkSwitchTick.pause (i := i) (.enter p) ctrl (fun eq => no (ip.symm.trans eq)) (fun eq => rx.1 (ip.symm.trans eq)),ip.symm ▸ rx⟩
      ⟨ParkSwitchTick.pause (i := i) (.leave p) (SlotModel.FaultDispatch.Journal.mid p)
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide))
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide)),
        by rw [p.trip.delivery.rip]; unfold ProcessFiles.Before; decide⟩,
      ⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem parkSwitchWrite (handler : Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = Direct.Schedule.root i)
    (target : Direct.Schedule.Installed b.cpu.external i) :
    Resume.PlanCost e sig (ProcessFiles.WithBefore (ParkSwitchTick w e sig i)) 1 k b (fun _ c => TrapSwitchRet w e i b c) := by
  refine parkSwitchOne handler h back seg (pc.symm ▸ Direct.Schedule.encoded_cr3.1)
    (fun eq => absurd (pc.symm.trans eq) (by decide))
    (by rw [pc]; unfold ProcessFiles.Before; decide) ?_
  intro n a _ path ha ba sa keep data caches ma fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have arg : a.cpu.GPR[7] = Direct.Schedule.root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ :=
    Direct.Schedule.switch_action ha clear (ma.pc.trans pc) arg (target.kept keep)
  exact ⟨c,o,edge,.inr r,r.stable,r.control.stores,
    ⟨r.ready,r.back ba,sa.transfer r.cs r.ss,caches.trans r.caches,
    r.next,r.selected,r.regs.trans regs,r.flags.trans ma.flags,data.trans r.data,
    r.mxcsr.trans (Direct.Schedule.trap_pauses_mxcsr path),fun sys => r.system (sys.transfer keep.regs),
    fr.trans r.stable⟩,carry⟩

theorem parkSwitchRet (handler : Trap.Handler w e sig)
    (h : TrapSwitchRet w e i b a)
    (stack : Inside Direct.Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ProcessFiles.WithBefore (ParkSwitchTick w e sig i)) 1 k a (fun _ c => TrapSwitchReturn w e i b ret c) := by
  refine parkSwitchOne handler h.ready h.back h.segments (h.next.symm ▸ Direct.Schedule.encoded_return.1)
    (fun eq => absurd (h.next.symm.trans eq) (by decide))
    (by rw [h.next]; unfold ProcessFiles.Before; decide) ?_
  intro j y _ path hy backing sy ky dy cache my fy clear
  have pc : y.cpu.RIP = 0x2074ef := my.pc.trans h.next
  have site : Trap.Site y.cpu.RIP Form.ret := .ofSlot (pc.symm ▸ Direct.Schedule.ip2074ef)
  have mt : Trap.Matches {view b with pc := 0x2074ef} (view y) :=
    ⟨pc,my.regs.trans h.regs,my.flags.trans h.flags,
      (h.stable.trans fy).mono fun _ hp => Trap.Inputs.stable hy.world hp⟩
  have guard : Form.ret.guard {view b with pc := 0x2074ef} := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,r,post,bc,res,carry⟩ := Trap.ordinary hy backing clear site g
  rw [eq] at res
  obtain ⟨_,issue,_⟩ := r.bus
  have empty : storesAt e (raiseSignal (sig j) y) = [] := issue.log
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ky.trans r.kept
  refine ⟨c,o,edge,.inl (.inr ⟨_,r⟩),Direct.Schedule.trap_ret_stable r,empty,
    ⟨post,bc,r.segments sy,h.caches.trans (cache.trans r.caches),out.pc.trans word,
      keep.root.trans h.selected,?_,?_,out.flags,
      h.data.trans (dy.trans r.data),
      (Direct.Schedule.trap_ret_mxcsr edge r).trans ((Direct.Schedule.trap_pauses_mxcsr path).trans h.mxcsr),
      fun sys => (h.system sys).transfer keep.regs,
      h.stable.trans (fy.trans (Direct.Schedule.trap_ret_stable r))⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem parkSwitchTrace (handler : Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = Direct.Schedule.root i)
    (target : Direct.Schedule.Installed b.cpu.external i)
    (stack : Inside Direct.Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ProcessFiles.WithBefore (ParkSwitchTick w e sig i)) 2 k b (fun _ c => TrapSwitchReturn w e i b ret c) :=
  (parkSwitchWrite (k := k) handler h back seg pc src target).bind (m := 1)
    fun mid => parkSwitchRet handler mid stack word low

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec.Switch

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.UserMap (ReloadWrite ReloadEvent reload_issue reload_write trap_reload_step)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16}

open Kernel.Proofs.Direct.LoaderBoundary (Avoids)

theorem clearOnce (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) :
    Resume.PlanCost e sig (ProcessFiles.WithBefore (ClearTick w e sig)) 1 k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Direct.Matches ⟨0x200ff7,b.cpu.GPR,(view b).flags,
          memStore b.cpu.external 0x20d1f0 0xffffffff#32⟩ (view c)) := by
  let x : View := {view b with pc := 0x200fed}
  have start : Direct.Matches x (view b) := ⟨pc,rfl,rfl,.refl _⟩
  have fixed : ∀ p, ClearBytes p → Resume.StableByte w p :=
    fun _ hp => Direct.Inputs.stable h.ready.world hp.input
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Direct.Matches x (view a))
    ⟨h.ready,h.memory.trap,h.seg,.refl _,.refl _,.refl _,start⟩ ?_ ?_
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ blocked
    have hz := ha.raise (sig t)
    have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    have ip : a.cpu.RIP = 0x200fed := ma.pc
    obtain ⟨guard',eq⟩ := ip200fed.stable ma SlotModel.currentSlot
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      Trap.ordinary (op := Form.legacyStoreImm32 (.rip 0xc1f9) 0xffffffff) ha ba clear
        (ip.symm ▸ Trap.Site.ofSlot ip200fed) guard'
    have same := ret.mxcsrOf Registry.PC.Mx.unchanged
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ ip200fed.bytes.1,ha.masked⟩
    have log : storesAt e (raiseSignal (sig t) a) = (Write.store 0x20d1f0 0xffffffff#32).journal :=
      issue.log
    have logSafe : Avoids ClearBytes (storesAt e (raiseSignal (sig t) a)) := log.symm ▸ clearStore
    refine ⟨c,o,edge,⟨⟨⟨⟨⟨⟨⟨.inr ⟨_,ret⟩,issue.guarded svc fixed clearStore⟩,ctrl⟩,same⟩,
      ?_⟩,?_,.inr logSafe⟩,.inr ⟨ip,log,res.ordinary.mem⟩⟩,by rw [ip]; unfold ProcessFiles.Before; decide⟩,
      ⟨post,after,ret.segments sa,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        ⟨res.pc,res.regs,res.flags,
          (ma.mem.storeBoth 0x20d1f0 0xffffffff#32).trans res.ordinary.mem⟩⟩,carry⟩
    · unfold Registry.PC.skip
      rw [ip]
      decide
    · rw [ip]
      decide
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x200fed := ma.pc
    have text : inText a.cpu.RIP := ip.symm ▸ ip200fed.bytes.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have enter := Trap.Interruption.enter p
    have leave := Trap.Interruption.leave p
    have inputs : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
      fun _ hp => Direct.Inputs.stable ha.world hp
    refine ⟨_,c,p.trip.detour
      ⟨?_,by rw [ip]; unfold ProcessFiles.Before; decide⟩
      ⟨?_,by rw [p.trip.delivery.rip]; unfold ProcessFiles.Before; decide⟩,
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView.ordinary⟩,p.consumes⟩
    · refine ⟨⟨⟨⟨⟨enter.guarded fixed,⟨fun _ => text,ha.masked⟩⟩,enter.mxcsr⟩,?_⟩,
        ?_,.inl enter⟩,.inl ⟨enter,enter.stable.mono inputs⟩⟩
      · unfold Registry.PC.skip
        rw [ip]
        decide
      · rw [ip]
        decide
    · refine ⟨⟨⟨⟨⟨leave.guarded fixed,FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,
        ?_,.inl leave⟩,.inl ⟨leave,leave.stable.mono inputs⟩⟩
      · unfold Registry.PC.skip
        rw [p.trip.delivery.rip]
        decide
      · rw [p.trip.delivery.rip]
        decide

theorem clearPlan (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) (root : b.cpu.CR3 = c6iMetalLayout.kernelPml4) :
    Resume.PlanCost e sig (ProcessFiles.WithBefore (ClearTick w e sig)) 1 k b (fun _ c => Cleared w e b c) := by
  apply (clearOnce (k := k) (sig := sig) he h pc).history.weaken
  rintro l c ⟨path,_,ready,back,seg,keep,data,cache,mt⟩
  have frame : Frame Direct.Inputs (memStore b.cpu.external 0x20d1f0 0xffffffff#32)
      c.cpu.external := mt.mem
  have tables := (clear_tables b.cpu.external).trans
    (frame.mono fun _ hp => Direct.Inputs.tables hp)
  have checked := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.rich.1.1.1
  exact ⟨h.ordinary checked ready back seg keep data tables,mt.pc,keep.root.trans root,
    mt.regs,data,cache,frame⟩

theorem clearMetadata (h : ClearTick w e sig k b c o) :
    Frame Direct.FsRun.Metadata b.cpu.external c.cpu.external := by
  rcases h.action with ⟨_,fr⟩ | ⟨_,_,fr⟩
  · exact fr.mono fun _ hp => Direct.PrepCopy.Pipe.metaInput hp
  refine Frame.trans ?_ (fr.mono fun _ hp => Direct.PrepCopy.Pipe.metaInput hp)
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  change 0x20d1f0 ≤ p.toNat at lo
  change p.toNat < 0x20d1f0 + 4 at hi
  unfold Direct.FsRun.Metadata Window at hp
  omega

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec
