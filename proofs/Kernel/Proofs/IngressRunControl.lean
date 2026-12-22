import Kernel.Proofs.IngressRunLive

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b c x y : PlatformState} {k : Nat} {o : StepObs} {t u : BusCpu}
  {pc : Addr} {op : Form} {I : Invariant} {J : Strengthening}

def CpuEq (x y : PlatformState) : Prop :=
  {x.cpu with external := y.cpu.external} = y.cpu

theorem CpuEq.raise (same : CpuEq x y) (s : Option AsyncSignal) :
    CpuEq (raiseSignal s x) (raiseSignal s y) := by
  have cpu := congrArg (raiseCpuSignal s) same
  rcases s with _ | (_ | _) <;> exact cpu

theorem Twin.cpuEq (rel : Twin x y t u) (e : PlatformEnv) (rx : Rx)
    (s : Option AsyncSignal) :
    CpuEq (complete e (raiseSignal s x) t).1
      (complete (withRx e rx) (raiseSignal s y) u).1 := by
  let r := (complete (withRx e rx) (raiseSignal s y) u).1.cpu.external
  have cpu := congrArg (fun z : BusCpu => ({z with external := r} : X86.State Ram)) rel.cpu
  exact cpu

def Outside (J : Strengthening) : Strengthening := fun w e rx sig b k x y =>
  (CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false) ∨ J w e rx sig b k x y

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem support_public (p : Addr) (hp : Support p) : ¬ Excluded p := by
  intro hit
  have inside := regionExcluded (.inl hp) hit
  rw [InterruptFrame.inside] at inside
  unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at hp
  omega

theorem Pair.twinOfReplay (h : Pair J w e rx sig b k x y) (same : CpuEq x y)
    (keep : Frame Excluded x.cpu.external t.external.ram)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (replay : ∀ {m : Ram} (status : UInt8),
      AgreeOutside Excluded m (raiseSignal (sig k) x).cpu.external →
      letI : Bindings := bindAt e (raiseSignal (sig k) x)
      ∃ v, Uart.instruction {(raiseSignal (sig k) x).cpu with external := m} status =
        some (.next v) ∧ Replay Excluded t v ⟨m,status,[],[]⟩) :
    Twin x y t u := by
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have clock := (l.2.1.trans h.clockL).trans (r.2.1.trans h.clockR).symm
  have agree : AgreeOutside Excluded (raiseSignal (sig k) y).cpu.external
      (raiseSignal (sig k) x).cpu.external := by
    rw [l.2.2.2.2.1,r.2.2.2.2.1]
    exact fun p hp => (h.ram.1 p hp).symm
  obtain ⟨v,step,rel⟩ := replay (e.uartStatus (raiseSignal (sig k) y).stepNum) agree
  have eq := same.raise (sig k)
  unfold CpuEq at eq
  have actual : BusStep (withRx e rx) (raiseSignal (sig k) y) v := by
    unfold BusStep
    rw [← clock,← eq]
    exact step
  have unique := RunSecurity.bus_unique actual right
  subst v
  refine ⟨rel.agree.cpu,rel.agree.uart,rel.journal,?_⟩
  intro p
  by_cases excluded : Excluded p
  · refine .inr ⟨keep p excluded,?_⟩
    rw [← r.2.2.2.2.1]
    exact rel.untouched p excluded
  · exact .inl (rel.agree.ram p excluded)

theorem Pair.ordinaryTwin (h : Pair J w e rx sig b k x y) (same : CpuEq x y)
    (site : Site pc op) (wit : Live.Witness w e sig pc op k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Twin x y t u := by
  obtain ⟨z,issued,bus,_⟩ := wit.issued
  have eq := RunSecurity.bus_unique bus left
  subst z
  have keep := issued.frame
  rw [(raised_fields (sig k) x).2.2.2.2.1] at keep
  apply h.twinOfReplay same (keep.mono fun p hp w => support_public p (.workspace w) hp) right
  intro m status agree
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have pre := wit.ready.cpu.raise (sig k)
  have viewEq : view a = view x := view_raise (sig k) x
  have ip : a.cpu.RIP = pc := (congrArg View.pc viewEq).trans wit.ip
  have guard : op.guard (view a) := viewEq.symm ▸ wit.guard
  obtain ⟨v,z,hv,hz,rel⟩ :=
    Site.replay (s := input e a) (op := op) (ip.symm ▸ site) a.tsc rfl pre.vmx
      (pre.cpuInput wit.clear) guard ⟨m,status,[],[]⟩ support_public agree rfl rfl
  have unique := RunSecurity.bus_unique (show BusStep e a v from hv) left
  subst v
  exact ⟨z,hz,rel⟩

theorem Context.nextStage (h : Context I (Stage J) w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (cpu : ∀ a, ¬ Excluded a ∨ Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k a →
      RxPair.CpuByte x y t.external.ram u.external.ram a)
    (back : PrivateBacked t.external.ram) (other : PrivateBacked u.external.ram)
    (next : let l := (complete e (raiseSignal (sig k) x) t).1
            let r := (complete (withRx e rx) (raiseSignal (sig k) y) u).1
            Together l r ∨ J w e rx sig b (k+1) l r) :
    Stage J w e rx sig b (k+1) (complete e (raiseSignal (sig k) x) t).1
      (complete (withRx e rx) (raiseSignal (sig k) y) u).1 := by
  have io := h.ioRelated (n := u.external.ram) left
    (fun a ha => (back a ha).trans (other a ha).symm)
    (fun a _ outside => cpu a (.inl outside))
  have fx := h.deviceStep (u := u) left io cpu
  have post := h.pair.ram.step h.left.covered h.left.actual left.retire
    (replay_complete left) (replay_complete right) fx.2
  refine ⟨h.recordProducer h.pair.extra.history,?_,next⟩
  intro a
  by_cases ha : Excluded a
  · exact iff_of_true (other.complete right a ha) (back.complete left a ha)
  · rw [post.1 a ha]

theorem Context.cpuTwin (h : Context I (Stage J) w e rx sig b k x y)
    (same : CpuEq x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (rel : Twin x y t u) (back : PrivateBacked t.external.ram)
    (next : let l := (complete e (raiseSignal (sig k) x) t).1
            let r := (complete (withRx e rx) (raiseSignal (sig k) y) u).1
            Together l r ∨ J w e rx sig b (k+1) l r) :
    Effects (Stage J) w e rx sig b k x y t u := by
  have extra := h.nextStage left right (fun p _ => rel.mem p)
    back (rel.backed h.pair.extra.backing back) next
  have before := congrArg (fun z : X86.State Ram => z.traceEventsRev.length)
    (same.raise (sig k))
  have after := congrArg (fun z : BusCpu => z.traceEventsRev) rel.cpu
  change (raiseSignal (sig k) x).cpu.traceEventsRev.length =
    (raiseSignal (sig k) y).cpu.traceEventsRev.length at before
  change t.traceEventsRev = u.traceEventsRev at after
  refine h.effectsOfCpu left (fun a _ => rel.presence h.pair.extra.backing a)
    (fun p _ => rel.mem p) (congrArg (·.CPL) rel.cpu)
    (fun _ => rel.cpu) ?_ ?_ rel.uart extra
  · rw [before,after]
  · rw [before,after]

theorem Context.twinAfter (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (rel : Twin x y t u) (back : PrivateBacked t.external.ram)
    (ist : t.Event_Blocked.NMI_BLOCKED = false ∨
      Frame (NmiFrameBytes awsInterruptProfile) t.external.ram u.external.ram) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  apply h.cpuTwin same left right rel back
  rcases ist with free | frame
  · exact .inr (.inl ⟨rel.cpuEq e rx (sig k),free⟩)
  · refine .inl ⟨rel.cpuEq e rx (sig k),?_⟩
    intro p hp
    rw [h.right.nmiFrame right p hp,h.left.nmiFrame left p hp]
    exact frame p hp

theorem Context.userEffects (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (user : x.cpu.CPL = 3)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (rel : Twin x y t u) (back : PrivateBacked t.external.ram)
    (ist : t.Event_Blocked.NMI_BLOCKED = false ∨
      Frame (NmiFrameBytes awsInterruptProfile) t.external.ram u.external.ram) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u :=
  h.twinAfter (h.pair.user user) left right rel back ist

theorem Context.ordinaryEffects (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (site : Site pc op) (wit : Live.Witness w e sig pc op k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  have rel := h.pair.ordinaryTwin same site wit left right
  have back := ((Replayable.ordinary site wit).retired pre left).2
  apply h.twinAfter same left right rel back
  apply Or.inl
  obtain ⟨z,issue,bus,_⟩ := wit.issued
  have eq := RunSecurity.bus_unique bus left
  subst z
  have free := (wit.ready.raise (sig k)).cpu.free
  exact (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans free

end Kernel.Proofs.Direct.RunIngress
