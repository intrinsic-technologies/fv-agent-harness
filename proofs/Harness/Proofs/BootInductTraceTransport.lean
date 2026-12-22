import Harness.Proofs.BootInductTrace
import Harness.Proofs.IrqReleaseErasedBoot
import Harness.Proofs.IrqErasedCopies
import Harness.Proofs.IrqErasedPipes
import Harness.Proofs.ToolsSharedIO

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.BootInduct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.Execution
open Low Low.Channel Release
open Low.Sched (M)

variable {r : KernelRun} {v : Irq.View} {a b t : Nat}

private theorem read16 (m : Ram) (a : Word) :
    (ramReadU16 m a).toNat = (memLoad m a 16).toNat := by
  unfold ramReadU16 memLoad
  rw [show 16 / 8 = 2 from rfl,show List.range 2 = [0,1] from rfl]
  have byte (x : Word) : memByte m x = ramReadByte m x := rfl
  have zeroOr (x : BitVec 16) : 0 ||| x = x := BitVec.zero_or
  simp only [List.foldl_cons,List.foldl_nil,BitVec.add_zero,
    show BitVec.ofNat 64 1 = (1 : Word) from rfl,byte,show 8 * 0 = 0 from rfl,
    show 8 * 1 = 8 from rfl,BitVec.shiftLeft_zero,zeroOr]
  apply congrArg BitVec.toNat
  change (ramReadByte m a).toUInt16.toBitVec |||
    ((ramReadByte m (a+1)).toUInt16.toBitVec <<< 8) = _
  have hu (b : UInt8) : b.toUInt16.toBitVec = BitVec.ofNat 16 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    have : b.toNat < 256 := b.toBitVec.isLt
    simp only [UInt16.toNat_toBitVec,UInt8.toNat_toUInt16,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hu,hu]

private theorem masked {m : Ram} {s : Fin 16} {fd : Fin 32}
    (word : ramReadU32 m (fdAddr s fd) &&& 0x20000 = 0x20000) :
    fdFlags m s fd &&& 2#8 ≠ 0#8 := by
  have read : (ramReadU32 m (fdAddr s fd)).toBitVec = memLoad m (fdAddr s fd) 32 :=
    BitVec.eq_of_toNat_eq (Pipes.bits m _)
  have w : (ramReadU32 m (fdAddr s fd)).toBitVec &&& 0x20000#32 = 0x20000#32 :=
    congrArg UInt32.toBitVec word
  rw [read] at w
  have high := congrArg (fun x : BitVec 32 => x.getLsbD 17) w
  intro eq
  unfold fdFlags at eq
  rw [fdFlagsAddr_eq,memLoad8_at2_of_32] at eq
  have low := congrArg (fun x : BitVec 8 => x.getLsbD 1) eq
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_extractLsb',
    show (2#8).getLsbD 1 = true from rfl,
    show (0x20000#32).getLsbD 17 = true from rfl,
    show (0#8).getLsbD 1 = false from rfl,show 1 < 8 from by decide,
    decide_true,Bool.true_and,Bool.and_true] at high low
  exact Bool.noConfusion (high.symm.trans low)

private theorem mapped (s : Fin 16) (fd : Fin 32) :
    Transport.fdAddr KernelLinkMap.pinned s fd = fdAddr s fd := by
  rw [Transport.fdAddr,← Roles.procAddr_eq]
  rfl

private theorem owner (d : Harness.Pipe) (wr : Bool) :
    ∀ (s : Fin 16) (fd : Fin 32),
      Transport.endpoint s.val fd.val = (Pipes.object d wr).val + 1 →
      s = Pipes.actor d wr := by
  cases d <;> cases wr <;> decide +kernel

private theorem capZero {m : Ram} (a : Word) (z : ramReadU32 m a = 0) :
    memLoad m a 32 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [← Pipes.bits,z]
  rfl

def BootObject (r : KernelRun) (t n : Nat) : Prop :=
  let addr := Transport.openFileAddr KernelLinkMap.pinned (n-1)
  let kind := (ramReadU32 (M r t) (addr+4)).toNat
  let p := (ramReadU32 (M r t) (addr+8)).toNat
  (kind = 3 ∨ kind = 4) ∧ Transport.bootPipe KernelLinkMap.pinned r.state t p

structure LivePolicy (r : KernelRun) (t : Nat) : Prop where
  valid : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → FdValidTable (M r t) s
  net : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → s ≠ 0 → canNet (M r t) s = 0
  roles : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → s = 0 ∨ s = 2 →
    canFs (M r t) s = 0 ∧ canFork (M r t) s = 0
  pipes : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → ∀ fd d wr,
    fdOfile (M r t) s fd = (Pipes.object d wr).val + 1 →
    BootObject r t (fdOfile (M r t) s fd) →
    s = Pipes.actor d wr ∧ fdFlags (M r t) s fd &&& 2#8 ≠ 0#8

theorem live_at_every_user_cut (kernel : Kernel) (cov : r.Covered t)
    (ring : (r.state t).cpu.CPL = 3) : LivePolicy r t := by
  have user := ((((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 t cov).2.2.2.2.2.1 ring)
  have desc := user.2.2.1.2
  have roles := user.2.2.2
  constructor
  · intro s live fd
    have entry := desc s fd live
    dsimp only at entry
    rw [mapped,read16] at entry
    by_cases free : fdOfile (M r t) s fd = 0
    · exact Nat.le_trans (Nat.le_of_eq free) (Nat.zero_le _)
    exact (entry free).1
  · intro s live ne
    have zero : Transport.procField KernelLinkMap.pinned (r.state t) s
        KernelLinkMap.pinned.procNetCapOff = 0 :=
      Classical.byContradiction (fun nz => ne ((roles s live).2 nz).1)
    rw [Transport.procField,← Roles.procAddr_eq] at zero
    exact capZero _ zero
  · intro s live whereAt
    have small : s.val < 3 := by rcases whereAt with rfl|rfl <;> decide
    obtain ⟨_,j,le,_,all⟩ := (roles s live).1 small
    obtain ⟨_,_,_,_,fs,fork⟩ := all t le (Nat.le_refl t)
    have ne : s.val ≠ 1 := by rcases whereAt with rfl|rfl <;> decide
    rw [ite_eq_right ne,Transport.procField,← Roles.procAddr_eq] at fs fork
    exact ⟨capZero _ fs,capZero _ fork⟩
  · intro s live fd d wr number obj
    have entry := desc s fd live
    dsimp only at entry
    rw [mapped,read16] at entry
    have nz : fdOfile (M r t) s fd ≠ 0 := by omega
    obtain ⟨_,_,flag,_,j,ep⟩ := (entry nz).2.2 obj.1 obj.2
    exact ⟨owner d wr s j (ep.trans number),masked flag⟩

end JobChannel.HTTPS.Agent.BootInduct

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Low Low.Channel Unified
open Low.Sched (M)
open _root_.JobChannel.Harness KernelRamfs
open Disclosure hiding sent
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {ρ σ : Type} {d : Device.Driver σ} {tls : Engine ρ AppInput}
  {z : ρ} {x : Session} {log : Pipes.Tape} {w : WorkspaceRun}
  {v : Irq.View} {k n : Nat}

end JobChannel.HTTPS.Agent.Release
