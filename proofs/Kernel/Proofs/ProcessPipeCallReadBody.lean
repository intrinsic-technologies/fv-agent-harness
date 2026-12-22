import Kernel.Proofs.ProcessPipeCallRead
import Kernel.Proofs.ProcessPipeCallBound

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta)
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysRead hiding before_pipe pipe_zero early probe branch
open Kernel.Proofs.Direct.SlotModel.SysTransition (phys_kstack NonRow PhysKeep)
open Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead
  (before_pipe pipe_zero early probe branch)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {w : InitialWorld} {C : Prop} {i p : Fin 16} {j : Fin 128}
  {s ret : Addr} {x : View}

def ReadRangeKeep (n : Nat) (q : Addr) : Prop := PhysKeep q ∧ (0 < n → ¬ BootRows q)

abbrev RangeTrack (w : InitialWorld) (C : Prop) (m : Ram) (i : Fin 16) (va : Addr) (n : Nat) :=
  HighCert.ATrackC w C (ReadRangeKeep n) (fun _ => False) (target m i va n)

private theorem commitStack {n : Nat} (q : Addr) (hp : ReadRangeKeep n q) : ¬ StackCopy.KStack q :=
  phys_kstack q hp.1

noncomputable def readSize (x : View) (i p : Fin 16) : Nat :=
  if permitted x i (amount x p) = 0 then amount x p else 0

structure Response (i p : Fin 16) (s ret : Addr) (x y : View) : Prop where
  effect : PipeResult i p s ret x y
  bytes : 0 < readSize x i p → ReadBytes i p x (readSize x i p) y.ram

private theorem probeTrack (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc .pinned i) (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    ∃ k, ∀ {y}, Probe s x p y → RangeTrack w C x.ram i x.regs[2] (readSize x i p) k y
      (Response i p s ret x) := by
  obtain ⟨k,run⟩ := Secure.guardPipeX h st ctx arg (delta p) (bump (amount x p))
  by_cases ok : permitted x i (amount x p) = 0
  · obtain ⟨t,go⟩ := readTrack hw Ci h st ctx arg p (amount_pos nz ne) (amount_le x p) ok
    refine ⟨2+(k+t),?_⟩
    intro y a
    rw [readSize,ite_eq_left ok]
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (before_pipe a ne) commitStack) ?_
    intro u b
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run b) commitStack) ?_
    intro z g
    change Guarded false s ret (delta p) (bump (amount x p)) (permitted x i (amount x p)) x z at g
    rw [ok] at g
    refine ((go g).mono (K' := ReadRangeKeep (amount x p))
      (fun _ hp => ⟨hp.1,hp.2 (amount_pos nz ne)⟩)).weaken ?_
    rintro v ⟨piped,bytes⟩
    exact ⟨by simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_left ok] using piped,
      fun _ => by simpa only [readSize,ite_eq_left ok] using bytes⟩
  refine ⟨2+(k+8),?_⟩
  intro y a
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (before_pipe a ne) commitStack) ?_
  intro u b
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run b) commitStack) ?_
  intro z g
  refine (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected
      g h st ok) commitStack).weaken ?_
  intro v out
  exact ⟨by simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right ok] using out,
    fun pos => by rw [readSize,ite_eq_right ok] at pos; omega⟩

private theorem selectedTrack (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x)
    (st : Stack s) (ctx : Resident x.ram i) (arg : x.regs[7] = proc .pinned i)
    (obj : (object x.ram j).toNat = p.val) :
    ∃ k, ∀ {y}, y.pc = 0x2025a9 → Args s x j y →
      RangeTrack w C x.ram i x.regs[2] (readSize x i p) k y (Response i p s ret x) := by
  by_cases nz : x.regs[1] = 0
  · refine ⟨12,?_⟩
    intro y pc a
    refine (HighCert.ATrackC.ofStack (early h a.sp a.mem
      (pipe_zero pc (a.len.trans nz))) commitStack).weaken ?_
    rintro z ⟨r,mem⟩
    refine ⟨?_,fun pos => ?_⟩
    · rw [PipeResult,ite_eq_left nz]
      exact Stopped.spilled h st r mem
    · simp [readSize,amount,count,nz] at pos
  by_cases ne : available x.ram p = 0
  · refine ⟨7+13,?_⟩
    intro y pc a
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
      (probe h st pc a nz obj) commitStack) ?_
    intro u b
    refine (HighCert.ATrackC.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty
        b h st ne) commitStack).weaken ?_
    rintro z ⟨r,mem⟩
    refine ⟨?_,fun pos => ?_⟩
    · rw [PipeResult,ite_eq_right nz,ite_eq_left ne]
      exact Stopped.spilled h st r mem
    · simp [readSize,amount,ne] at pos
  obtain ⟨k,go⟩ := probeTrack hw Ci h st ctx arg nz ne
  exact ⟨7+k,fun pc a => HighCert.ATrackC.bind
    (HighCert.ATrackC.ofStack (probe h st pc a nz obj) commitStack) fun _ b => go b⟩

theorem readRangeBody (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s)
    (ctx : Resident x.ram i) (arg : x.regs[7] = proc .pinned i)
    (used : Used i x j) (kind : tag x.ram j = 3) (obj : (object x.ram j).toNat = p.val) :
    ∃ k, RangeTrack w C x.ram i x.regs[2] (readSize x i p) k x fun y =>
      Post i s ret x y ∧ Response i p s ret x y ∧ Bounded x.regs[1] y.regs[0] := by
  obtain ⟨d,fd,slot⟩ := used.lookup
  obtain ⟨k,run⟩ := selectedTrack hw Ci h st ctx arg obj
  have proof : RangeTrack w C x.ram i x.regs[2] (readSize x i p) (22+(4+checks (tag x.ram j))+k)
      x (Response i p s ret x) := by
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
      (branch (j := j) h st arg fd slot) commitStack) ?_
    rintro y ⟨pc,a⟩
    rw [kind] at pc
    exact run pc a
  refine ⟨_,(HighCert.ATrackC.keep proof).weaken ?_⟩
  rintro y ⟨out,kept⟩
  have effect := ReadEffect.of_pipe used kind obj out.effect
  exact ⟨⟨effect.back,effect,kept⟩,out,readBounded out.effect⟩

theorem readBody (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s)
    (ctx : Resident x.ram i) (arg : x.regs[7] = proc .pinned i)
    (used : Used i x j) (kind : tag x.ram j = 3) (obj : (object x.ram j).toNat = p.val) :
    ∃ k, CommitTrack w C x.ram i x.regs[2] (readSize x i p) k x fun y =>
      Post i s ret x y ∧ Response i p s ret x y ∧ Bounded x.regs[1] y.regs[0] := by
  obtain ⟨n,proof⟩ := readRangeBody hw Ci h st ctx arg used kind obj
  exact ⟨n,proof.mono fun _ hp => ⟨hp.1,fun _ => hp.2⟩⟩

end Kernel.Proofs.Direct.ProcessPipeCall
