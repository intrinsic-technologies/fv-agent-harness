import Kernel.Proofs.ChildRowSinglePlan

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel Kernel.Proofs.Direct.SlotModel.SysRead
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta)
open Kernel.Proofs.Direct.ProcessPipeCall (readSize Response readCopy readFrame readBounded Bounded)
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {C : Prop} {w : InitialWorld} {i p : Fin 16} {j : Fin 128} {sp ret : Addr} {x : View}

private theorem away (q : Addr) (h : ChildKeep.ParkKeep q) : ¬ StackCopy.KStack q := h.kstack

private theorem copiedReply (pieces : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller sp ret x) (st : Stack sp) (ctx : Resident x.ram i)
    (arg : x.regs[7] = Transport.proc .pinned i) (nz : x.regs[1] ≠ 0)
    (ne : available x.ram p ≠ 0) (ok : permitted x i (amount x p) = 0) :
    ∃ k, ∀ {y}, Guarded false sp ret (delta p) (bump (amount x p)) 0 x y →
      PrefixTrack w C i k y (ReadStop true (Response i p sp ret x)) := by
  have pos := amount_pos nz ne
  have le := amount_le x p
  have size : (bump (amount x p)).toNat ≤ 4096 := by
    rw [bump,addr_nat (by omega)]
    exact le
  obtain ⟨cost,run⟩ := pieces.copy (C := C) hw Ci false st ctx
    x.regs[2] (bump (amount x p)) size
  refine ⟨(4+(7*amount x p+4))+cost,?_⟩
  intro y g
  refine SlotModel.HighCert.ATrackTP.bind
    (pieces.ring (p := p) (n := amount x p) h st arg pos le g) ?_
  rintro u ⟨b,ring⟩
  refine (run b.pc b.src).weaken ?_
  intro z c
  have bytes := readCopy st ctx g b ring c le ok
  have stop := b.beforeConsume h st (c.post st b.src) ok pos le (Nat.min_le_left _ _)
  unfold ReadStop at stop ⊢
  rw [ite_eq_left rfl] at stop ⊢
  obtain ⟨q,n,s,r,a,pc,ptr,bx,nz',cap,avail,caller,stack,rsp,words,done⟩ := stop
  refine ⟨q,n,s,r,a,pc,ptr,bx,nz',cap,avail,caller,stack,rsp,words,?_⟩
  intro t back mem
  refine ⟨?_,fun _ => ?_⟩
  · simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_left ok] using done t back mem
  rw [readSize,ite_eq_left ok]
  apply readFrame bytes
  rw [mem]
  refine (PrepCopy.Pipe.consume_frame q n z.ram).mono ?_
  intro d hd
  have := Direct.UserCopy.Bulk.slot_high hd
  have := PrepCopy.Pipe.head_nat q
  unfold Window
  omega

private theorem probeReply (pieces : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller sp ret x) (st : Stack sp) (ctx : Resident x.ram i)
    (arg : x.regs[7] = Transport.proc .pinned i)
    (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    ∃ pending k, ∀ {y}, Probe sp x p y →
      PrefixTrack w C i k y (ReadStop pending (Response i p sp ret x)) := by
  obtain ⟨k,run⟩ := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.guard
    false h st ctx arg (delta p) (bump (amount x p))
  by_cases ok : permitted x i (amount x p) = 0
  · obtain ⟨t,go⟩ := copiedReply pieces hw Ci h st ctx arg nz ne ok
    refine ⟨true,2+(k+t),?_⟩
    intro y a
    refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) away) ?_
    intro u b
    refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack (run b) away) ?_
    intro z g
    change Guarded false sp ret (delta p) (bump (amount x p)) (permitted x i (amount x p)) x z at g
    rw [ok] at g
    exact go g
  refine ⟨false,2+(k+8),?_⟩
  intro y a
  refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) away) ?_
  intro u b
  refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack (run b) away) ?_
  intro z g
  refine (SlotModel.HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) away).weaken ?_
  intro t out
  change Response i p sp ret x t
  refine ⟨?_,fun pos => ?_⟩
  · simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right ok] using out
  rw [readSize,ite_eq_right ok] at pos
  omega

private theorem selectedReply (pieces : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller sp ret x) (st : Stack sp) (ctx : Resident x.ram i)
    (arg : x.regs[7] = Transport.proc .pinned i) (obj : (object x.ram j).toNat = p.val) :
    ∃ pending k, ∀ {y : View}, y.pc = 0x2025a9 → Args sp x j y →
      PrefixTrack w C i k y (ReadStop pending (Response i p sp ret x)) := by
  by_cases nz : x.regs[1] = 0
  · refine ⟨false,12,?_⟩
    intro y pc a
    refine (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem
        (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.pipe_zero pc (a.len.trans nz))) away).weaken ?_
    rintro z ⟨r,mem⟩
    change Response i p sp ret x z
    refine ⟨?_,fun pos => ?_⟩
    · rw [PipeResult,ite_eq_left nz]
      exact Stopped.spilled h st r mem
    simp [readSize,amount,count,nz] at pos
  by_cases ne : available x.ram p = 0
  · refine ⟨false,7+13,?_⟩
    intro y pc a
    refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz obj) away) ?_
    intro u b
    refine (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty b h st ne) away).weaken ?_
    rintro z ⟨r,mem⟩
    change Response i p sp ret x z
    refine ⟨?_,fun pos => ?_⟩
    · rw [PipeResult,ite_eq_right nz,ite_eq_left ne]
      exact Stopped.spilled h st r mem
    simp [readSize,amount,ne] at pos
  obtain ⟨pending,k,go⟩ := probeReply pieces hw Ci h st ctx arg nz ne
  exact ⟨pending,7+k,fun pc a => SlotModel.HighCert.ATrackTP.bind
    (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz obj) away)
      fun _ b => go b⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem trackedPipe (pieces : PrefixPieces) {e : PlatformEnv}
    {sig : SignalSchedule} {a : PlatformState} {o : Fin 128} {u : Nat}
    (Ci : C → i ≠ 0) (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.HighCert.Ready w e a) (seg : Trap.Segments a)
    (h : Caller sp ret (view a)) (st : Stack sp) (ctx : Resident a.cpu.external i)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) (used : Used i (view a) o)
    (kind : tag a.cpu.external o = 3) (obj : (object a.cpu.external o).toNat = p.val) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (TrackedReply w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) a) n u a
      (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (fun y => SysRead.Post i sp ret (view a) y ∧ Response i p sp ret (view a) y ∧
          Bounded a.cpu.GPR[1] y.regs[0]) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  change tag (view a).ram o = 3 at kind
  change (object (view a).ram o).toNat = p.val at obj
  obtain ⟨d,fd,slot⟩ := used.lookup
  obtain ⟨pending,k,run⟩ := selectedReply pieces ready.world Ci h st ctx arg obj
  let x := view a
  have body : PrefixTrack w C i (22+(4+checks (tag x.ram o))+k)
      x (ReadStop pending (Response i p sp ret x)) := by
    refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := o) h st arg fd slot) away) ?_
    rintro y ⟨pc,entry⟩
    rw [kind] at pc
    exact run pc entry
  refine runTrackedReply (C := C) (sig := sig) (u := u) (i := i) (n := 22+(4+checks (tag x.ram o))+k)
    (pending := pending) (Q := fun y => SysRead.Post i sp ret x y ∧ Response i p sp ret x y ∧
      Bounded a.cpu.GPR[1] y.regs[0])
    he ready seg kc ?_ (by intro _; omega)
  refine (SlotModel.HighCert.ATrackTP.keep body).weaken ?_
  rintro y ⟨stop,kept⟩
  refine stop.map ?_
  intro z out preserved
  have effect := ReadEffect.of_pipe used kind obj out.effect
  exact ⟨⟨effect.back,effect,fun f hf => preserved f (kept f hf)⟩,out,readBounded out.effect⟩

theorem workerPlan (pieces : PrefixPieces) : WorkerPlan := by
  intro w e sig p sp ret u a o he ready seg h st ctx arg _hret kc used kind obj
  exact trackedPipe pieces (C := True) (i := 1) (p := p) (u := u) (sig := sig)
    (fun _ => by decide) he ready seg h st ctx arg kc used kind obj

end Kernel.Proofs.Direct.ChildRow
