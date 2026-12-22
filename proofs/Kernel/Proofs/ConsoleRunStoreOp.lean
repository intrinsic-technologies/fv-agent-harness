import Kernel.Proofs.ConsoleRunStore
import Kernel.Proofs.HighCertJournal
import Kernel.Proofs.HighCertPrivate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.PageStore
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def log (p : Addr) (_ : UInt8) := Wipe.page.area p
def noneHeld (_ : Addr) : Prop := False

structure Operation (x : View) (pc next p : Addr) (v : BitVec 8) (op : Form) : Prop where
  site : HighCert.Site noneHeld pc op
  skip : pc ≠ KernelLinkMap.pinned.execCloexecPc
  inside : Wipe.page.area p
  ip : x.pc = pc
  guard : op.guard x
  pub : ∀ w, HighCert.Public w op
  effect : ∀ sample, op.eval x sample = ⟨next,x.regs,x.flags,.store p v⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {b a c : PlatformState} {o : StepObs} {x : View} {pc next p : Addr} {v : BitVec 8}
  {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem protect (hw : valid w) : HighCert.Protects w log :=
  fun _ _ h => (Wipe.separated h hw).1

omit [Kernel.Proofs.NetworkConfig] in
theorem put_public (hp : Wipe.page.area p) (r am) : HighCert.Public w (put p r am) := by
  intro hw x m f g
  change HighCert.Store x.ram (x.ea am (2+am.tail.length)) p 1 at g
  refine ⟨g.frame (f.mono ?_),fun _ => rfl⟩
  intro q h
  have eq : q = p := by
    rw [addr_eq]
    unfold Window at h
    omega
  exact eq.symm ▸ fun hit => (Wipe.separated hp hw).1 (.inr (.inl hit))

omit [Kernel.Proofs.NetworkConfig] in
theorem mac (back : Wipe.page.backed x.ram) (hi : i < 6)
    (ip : x.pc = 0x208c16) (di : x.regs[7] = Wipe.page.linear) (cx : x.regs[1] = bump i) :
    Operation x 0x208c16 0x208c1d (dst (1056+i)) (x.regs[2].setWidth 8) (macOp i) := by
  have area := inside (by omega : 1056+i < 4096)
  refine ⟨ip208c16 hi,by decide,area,ip,mac_guard back hi di cx,
    fun _ => put_public area _ _,?_⟩
  intro sample
  change Effect.mk (x.pc + 7) x.regs x.flags (.store (dst (1056+i)) (x.regs[2].setWidth 8)) = _
  rw [ip]
  rfl

namespace Operation
variable (h : Operation x pc next p v op)
include h

omit [Kernel.Proofs.NetworkConfig] in
theorem journal (s : Sample) {q : Addr} {u : UInt8}
    (mem : (q,u) ∈ (op.eval x s).write.journal) : Wipe.page.area q := by
  rw [h.effect] at mem
  obtain ⟨n,lt,rfl,_⟩ := (BusMemory.entry_iff p q v u).mp mem
  have zero : n = 0 := by change n < 1 at lt; omega
  rw [zero,show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p]
  exact h.inside

omit [Kernel.Proofs.NetworkConfig] in
theorem origin : HighCert.Origin noneHeld log x pc op :=
  .memory h.site (fun s _ _ hit _ => h.journal s hit)

theorem stores (wit : HighCert.Witness noneHeld log w e sig k a c o x pc op)
    {q : Addr} {u : UInt8} (hit : (q,u) ∈ storesAt e (raiseSignal (sig k) a)) :
    Wipe.page.area q := by
  obtain ⟨_,issue,_⟩ := wit.bus
  rw [issue.log] at hit
  exact h.journal _ hit

end Operation

inductive Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {x : View} {pc next p : Addr} {v : BitVec 8} {op : Form}
      {k : Nat} {a c : PlatformState} {o : StepObs} : Operation x pc next p v op →
      HighCert.Witness noneHeld log w e sig k a c o x pc op → Checked w e sig k a c o
  | enter {k : Nat} {a d c : PlatformState} {o r : StepObs} : HighCert.Ready w e a → Nmi.LiveRoundTrip w e sig k a d c o r →
      Checked w e sig k a d o
  | leave {k : Nat} {a d c : PlatformState} {o r : StepObs} : HighCert.Ready w e a → Nmi.LiveRoundTrip w e sig k a d c o r →
      Checked w e sig (k+1) d c r

namespace Checked
variable (h : Checked w e sig k a c o)
include h

theorem trace : HighCert.Trace noneHeld log w e sig k a c o := by
  cases h with
  | issue _ wit => exact .issue wit
  | enter ready t => exact .enter ready t
  | leave ready t => exact .leave ready t

theorem tracked : Live.Tracked w e sig k a c o := by
  cases h with
  | issue act wit =>
    exact wit.live (protect wit.ready.cpu.world) ((act.pub w).atView act.site.stable)
  | enter _ t => exact .enter t
  | leave _ t => exact .leave t

theorem replays : MacLog.Replays e (raiseSignal (sig k) a) := h.trace.replays

theorem off_stack (normal : ¬ Resume.Delivered a c)
    {q : Addr} {u : UInt8} (hit : (q,u) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains q := by
  cases h with
  | issue act wit =>
    have := Wipe.bounds (act.stores wit hit)
    change ¬ (0x1208000 ≤ _ ∧ _ < 0x1209000)
    omega
  | enter _ t => exact (normal t.trip.block).elim
  | leave _ t => rw [t.trip.restore.stores] at hit; cases hit

end Checked
end Kernel.Proofs.Direct.Console.PageStore
