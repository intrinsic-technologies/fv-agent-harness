import Kernel.Proofs.FlowCertFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def SafeLog (xs : List (Addr × UInt8)) : Prop :=
  ∀ p v, (p,v) ∈ xs → ¬ Window 0x62a9c6 6 p ∧ ¬ Window 0x62a9d8 4 p

def Guarded (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop :=
  Tracked w e sig i b c o ∧ SafeLog (storesAt e (raiseSignal (sig i) b))

def SafeSite (x : View) (pc : Addr) (op : Form) : Prop :=
  (Site pc op ∧ ∀ s, SafeLog (op.eval x s).write.journal) ∨ DmaSite pc op

inductive GuardPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → GuardPath 0 x Q
  | issue {n x Q pc op} : SafeSite x pc op → x.pc = pc → op.guard x →
      (∀ sample, GuardPath n ((op.eval x sample).apply x) Q) → GuardPath (n+1) x Q

variable {x : View} {n m : Nat} {Q R : View → Prop} {pc : Addr} {op : Form}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b c d : PlatformState} {o r : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeSite.base (h : SafeSite x pc op) : Site pc op ∨ DmaSite pc op :=
  h.imp And.left id

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.path (h : GuardPath n x Q) : DmaCert n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g _ ih => exact .issue site.base ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.bind (h : GuardPath n x Q)
    (next : ∀ y, Q y → GuardPath m y R) : GuardPath (n+m) x R := by
  induction h with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.weaken (h : GuardPath n x Q) (f : ∀ y, Q y → R y) : GuardPath n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {j y}, j < limit → I j y → GuardPath cost y (I (j+1)))
    {j} (left : Nat) (count : j + left = limit) (h : I j x) :
    GuardPath (cost * left) x (I limit) := by
  induction left generalizing j x with
  | zero =>
    have eq : j = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.atPc (eq : x.pc = pc)
    (p : GuardPath n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : GuardPath n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaWrite.safeLog {z : Write} (h : DmaWrite z) : SafeLog z.journal := by
  intro p v hit
  cases z with
  | none => contradiction
  | @store k a val =>
    change Inside Dma a (k/8) at h
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p val v).mp hit
    have := (h.byte j hj).bounds
    unfold Window
    omega

theorem SafeSite.log (site : SafeSite x pc op) (ip : x.pc = pc) (guard : op.guard x)
    (h : Live.Ready w e b) (back : DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (hx : Matches x (view b)) : SafeLog (storesAt e b) := by
  have ip' : b.cpu.RIP = pc := hx.pc.trans ip
  rcases site with ⟨s,ok⟩ | dma
  · obtain ⟨g,eq⟩ := s.stable hx guard
    obtain ⟨t,ret⟩ := h.issue clear (ip'.symm ▸ s) g
    rw [ret.uniform.1.stores,ret.raw.bus,(Write.log ret.allowed _).1]
    rw [show (input e b).external.storesRev = [] from rfl]
    rw [List.append_nil,List.reverse_reverse,eq]
    exact ok _
  · obtain ⟨g,_⟩ := dma.stable hx guard
    obtain ⟨t,ret,allow,raw⟩ := DmaSite.issue (ip'.symm ▸ dma) h clear back g
      (sampleAt (input e b) op.bytes.length b.tsc)
    rw [ret.1.stores,raw.bus,(allow.log _).1]
    rw [show (input e b).external.storesRev = [] from rfl]
    rw [List.append_nil,List.reverse_reverse]
    exact allow.safeLog

theorem guardedPause (h : Live.Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Resume.Detour e sig (Guarded w e sig) i b (i+2) c := by
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  refine trip.trip.detour ⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,?_⟩
    ⟨⟨.leave trip,ring,.leave trip⟩,?_⟩
  · intro p v hit
    have hp := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) trip.trip.delivery.stores p v hit
    rw [InterruptFrame.inside] at hp
    unfold Window
    omega
  · rw [trip.trip.restore.stores]
    intro _ _ hit
    cases hit

end Kernel.Proofs.Direct.FlowCert
