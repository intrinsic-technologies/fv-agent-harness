import Kernel.Proofs.IngressIo
import Kernel.Proofs.InterruptReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open InterruptReplay (Region Uniform)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
  {rx : Rx} {sig : SignalSchedule} {b x y : PlatformState} {k : Nat} {t u : BusCpu} {a : Addr}

def Together (x y : PlatformState) : Prop :=
  {x.cpu with external := y.cpu.external} = y.cpu ∧
  Frame (NmiFrameBytes awsInterruptProfile) x.cpu.external y.cpu.external

structure Twin (x y : PlatformState) (t u : BusCpu) : Prop where
  cpu : {t with external := u.external} = u
  uart : t.external.writesRev = u.external.writesRev
  stores : t.external.storesRev = u.external.storesRev
  mem : ∀ a, RxPair.CpuByte x y t.external.ram u.external.ram a

omit [Kernel.Proofs.NetworkConfig] in
theorem Together.refl (x : PlatformState) : Together x x := ⟨rfl,.refl _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Together.cpu (h : Together x y) : {x.cpu with external := y.cpu.external} = y.cpu :=
  h.1

omit [Kernel.Proofs.NetworkConfig] in
theorem Together.frame (h : Together x y) :
    Frame (NmiFrameBytes awsInterruptProfile) x.cpu.external y.cpu.external := h.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Together.raise (h : Together x y) (s : Option AsyncSignal) :
    Together (raiseSignal s x) (raiseSignal s y) := by
  have cpu := congrArg (raiseCpuSignal s) h.cpu
  rcases s with _ | (_ | _) <;> exact ⟨cpu,h.frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem regionExcluded (hp : Region a) (ha : Excluded a) : NmiFrameBytes awsInterruptProfile a := by
  have gap : a.toNat < 0x1600000 ∨ 0x1a00000 ≤ a.toNat := by
    rcases hp with h | h | h
    · unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at h
      omega
    · exact .inl (Nat.lt_trans h.2 (by decide))
    · exact .inl (Nat.lt_trans ((InterruptFrame.inside a).mp h).2 (by decide))
  rcases ha with ⟨dma,_⟩ | ⟨stack,lo⟩ | ⟨lo,hi,_⟩
  · change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000 at dma
    omega
  · exact ⟨lo,stack.2⟩
  · change 0x1605000 ≤ a.toNat at lo
    change a.toNat < 0x1606000 at hi
    omega

theorem Pair.region (h : Pair J w e rx sig b k x y) (same : Together x y) :
    Frame Region x.cpu.external y.cpu.external := by
  intro p hp
  by_cases ha : Excluded p
  · exact same.frame p (regionExcluded hp ha)
  · exact (h.ram.1 p ha).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem untouched (step : Uniform e x t) :
    Frame (fun a => ¬ Region a) x.cpu.external t.external.ram := by
  obtain ⟨v,run,rel⟩ := step.2 (m := x.cpu.external)
    (e.uartStatus x.stepNum) (P := fun a => ¬ Region a)
    (fun _ h bad => bad h) (fun _ _ => rfl)
  have eq := RunSecurity.bus_unique (show BusStep e x v from run) step.1
  subst v
  exact rel.untouched

omit [Kernel.Proofs.NetworkConfig] in
theorem Together.replay (same : Together x y) (mem : Frame Region x.cpu.external y.cpu.external)
    (clock : x.tsc = y.tsc) (step : Uniform e x t) (rx : Rx) :
    ∃ u, BusStep (withRx e rx) y u ∧ Twin x y t u := by
  have agree : AgreeOutside (fun p => ¬ Region p) y.cpu.external x.cpu.external :=
    fun p hp => mem p (Classical.byContradiction hp)
  obtain ⟨u,run,rel⟩ := step.2 (e.uartStatus y.stepNum) (P := fun p => ¬ Region p)
    (fun _ h bad => bad h) agree
  refine ⟨u,?_,rel.agree.cpu,rel.agree.uart,rel.journal,?_⟩
  · unfold BusStep
    rw [← clock,← same.cpu]
    exact run
  · intro p
    by_cases hp : Region p
    · exact .inl (rel.agree.ram p (fun n => n hp))
    · exact .inr ⟨untouched step p hp,rel.untouched p hp⟩

theorem Pair.twin (h : Pair J w e rx sig b k x y) (same : Together x y)
    (step : Uniform e (raiseSignal (sig k) x) t) :
    ∃ u, BusStep (withRx e rx) (raiseSignal (sig k) y) u ∧ Twin x y t u := by
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have mem : Frame Region (raiseSignal (sig k) x).cpu.external (raiseSignal (sig k) y).cpu.external := by
    rw [l.2.2.2.2.1,r.2.2.2.2.1]
    exact h.region same
  have clock := (l.2.1.trans h.clockL).trans (r.2.1.trans h.clockR).symm
  obtain ⟨u,run,rel⟩ := (same.raise (sig k)).replay mem clock step rx
  refine ⟨u,run,rel.cpu,rel.uart,rel.stores,?_⟩
  intro p
  unfold RxPair.CpuByte
  rw [← l.2.2.2.2.1,← r.2.2.2.2.1]
  exact rel.mem p

theorem Reached.nmiFrame (h : Reached I w e sig b k x)
    (run : BusStep e (raiseSignal (sig k) x) t) :
    Frame (NmiFrameBytes awsInterruptProfile) t.external.ram
      (complete e (raiseSignal (sig k) x) t).1.cpu.external := by
  have boot := entry h.initial
  refine device_frame_on (w := w) run.retire run.ram ?_ ?_ (fun _ => InterruptFrame.off_nic h.initial.1)
  · rw [(raised_fields (sig k) x).1,h.cfg]
    exact boot.dma
  · rw [(raised_fields (sig k) x).1,h.cfg]
    exact boot.bar

theorem Context.together (h : Context I J w e rx sig b k x y) (same : Together x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) (rel : Twin x y t u) :
    Together (complete e (raiseSignal (sig k) x) t).1
      (complete (withRx e rx) (raiseSignal (sig k) y) u).1 := by
  refine ⟨?_,?_⟩
  · let ram := (complete (withRx e rx) (raiseSignal (sig k) y) u).1.cpu.external
    have eq := congrArg (fun z : BusCpu => ({z with external := ram} : X86.State Ram)) rel.cpu
    exact eq
  · intro p hp
    rw [h.right.nmiFrame right p hp,h.left.nmiFrame left p hp]
    rcases rel.mem p with eq | ⟨l,r⟩
    · exact eq.symm
    · exact r.trans ((same.frame p hp).trans l.symm)

omit [Kernel.Proofs.NetworkConfig] in
theorem Twin.presence (rel : Twin x y t u)
    (back : SameBacking y.cpu.external x.cpu.external) (a : Addr) :
    (peek t.external.ram a).isSome = (peek u.external.ram a).isSome := by
  rcases rel.mem a with eq | ⟨l,r⟩
  · rw [eq]
  · rw [l,r]
    exact Bool.eq_iff_iff.mpr (back a).symm

theorem Context.effectsOfTwin (h : Context I J w e rx sig b k x y) (same : Together x y)
    (back : SameBacking y.cpu.external x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t) (rel : Twin x y t u)
    (extra : J w e rx sig b (k+1) (complete e (raiseSignal (sig k) x) t).1
      (complete (withRx e rx) (raiseSignal (sig k) y) u).1) :
    Effects J w e rx sig b k x y t u := by
  have before := congrArg (fun c : X86.State Ram => c.traceEventsRev.length)
    (same.raise (sig k)).cpu
  have after := congrArg (fun c : BusCpu => c.traceEventsRev) rel.cpu
  have ring := congrArg (fun c : BusCpu => c.CPL) rel.cpu
  change (raiseSignal (sig k) x).cpu.traceEventsRev.length =
    (raiseSignal (sig k) y).cpu.traceEventsRev.length at before
  change t.traceEventsRev = u.traceEventsRev at after
  refine h.effectsOfCpu left (fun a _ => rel.presence back a) (fun p _ => rel.mem p)
    ring (fun _ => rel.cpu) ?_ ?_ rel.uart extra
  · rw [before,after]
  · rw [before,after]

end Kernel.Proofs.Direct.RunIngress
