import Harness.Proofs.ServiceSecureContract
import Harness.Proofs.ServiceKeyPipes
import Harness.Proofs.ServiceHistoryInterface

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd dstEnd dstAddr srcAddr)
open History.Machine (Layout Constants Tools Free Rep Delta Routine Space)
variable [DataModel σ] {root : X86.State σ} {lo hi : Nat}
  {book : History.State} {key : Option Bytes} {p : ByteArray}

structure Data (s : X86.State σ) (book : History.State) : Prop where
  layout : Layout s.external
  constants : Constants s.external
  tools : Tools s.external
  rep : Rep s.external book
  sentinel : memLoad s.external 0x1008a7750 32 = 0

structure InitialData (s : X86.State σ) : Prop where
  layout : Layout s.external
  constants : Constants s.external
  tools : Tools s.external
  mode : memLoad s.external 0x100166694 32 = 0
  projection : memLoad s.external 0x1003666a0 32 = 0
  provider : memLoad s.external 0x100466730 32 = 0
  seen : memLoad s.external 0x1008a7740 32 = 0
  sentinel : memLoad s.external 0x1008a7750 32 = 0

theorem InitialData.initial (h : InitialData s) : Data s History.initial :=
  ⟨h.layout,h.constants,h.tools,History.Machine.initialRep
    h.mode h.projection h.provider h.seen,h.sentinel⟩

theorem asDelta (ch : Binary.Change s t lo hi) (map : Mapped ServiceElf.image t) :
    Delta s.external t.external (fun j => lo ≤ j ∧ j < hi) := by
  refine ⟨fun x bad => ch.other _ (by omega),fun layout => ⟨?_,?_,?_,?_⟩,fun a => ch.rights a⟩
  · intro u same n lt; rw [same]; exact map n lt
  · intro u same x n range
    exact (ch.read (layout.read range)).of_external_eq same
  · intro u same x n range
    exact (ch.write (layout.write range)).of_external_eq same
  · exact fun x n ok => ch.rights (layout.rmw x n ok)

theorem Data.move (h : Data s book) (ch : Binary.Change s t lo hi)
    (map : Mapped ServiceElf.image t) (high : 0x1008a7754 ≤ lo) : Data t book := by
  have d := asDelta ch map
  have apart : Free (fun j => lo ≤ j ∧ j < hi) 0x100027000 0x1008a7754 :=
    fun _ _ under r => Nat.not_lt_of_le (Nat.le_trans high r.1) under
  exact ⟨d.live h.layout,h.constants.move d (apart.part (by decide) (by decide)),
    h.tools.move d (apart.part (by decide) (by decide)),
    h.rep.move d (apart.part (by decide) (by decide)),
    (d.load _ _ (by decide) (apart.part (by decide) (by decide))).trans h.sentinel⟩

variable {env : Secure.Environment σ} {value : Clock.Reading}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem arenaAddress {i : Nat} (lt : i < Secure.arenaSize) :
    (bump Secure.arenaAddr i).toNat < 0x100164688 := by
  rw [History.Machine.addr]
  all_goals
    simp only [show Secure.arenaAddr.toNat = 0x100060130 by rfl,Secure.arenaSize] at *
    omega

theorem arenaMove (ch : Binary.Change s t lo hi) (high : 0x100164688 ≤ lo)
    (zero : Secure.ZeroArena s.external) : Secure.ZeroArena t.external :=
  fun i lt => (ch.other _ (.inl (Nat.lt_of_lt_of_le (arenaAddress lt) high))).trans (zero i lt)

structure Static (root s : X86.State σ) : Prop where
  change : Binary.Change root s 0x10002e000 (2^64)
  pointers : ∀ x : Word, 0x10002e010 ≤ x.toNat → x.toNat < 0x10002e040 →
    PhysicalMemory.read s.external x = PhysicalMemory.read root.external x
  input : ∀ x : Word, 0x10016067c ≤ x.toNat → x.toNat < 0x100164688 →
    PhysicalMemory.read s.external x = PhysicalMemory.read root.external x ∨
    PhysicalMemory.read s.external x = some 0
  arena : Secure.ZeroArena root.external → Secure.ZeroArena s.external

theorem Static.move (h : Static root s) (ch : Binary.Change s t lo hi)
    (high : 0x100164688 ≤ lo) : Static root t := by
  have keep (x : Word) (lt : x.toNat < 0x100164688) :=
    ch.other x (.inl (Nat.lt_of_lt_of_le lt high))
  have step : Binary.Change s t 0x10002e000 (2^64) :=
    ⟨ch.rights,fun x le => keep x (by have := x.isLt; omega)⟩
  exact ⟨h.change.then step,fun x l r => (keep x (by omega)).trans (h.pointers x l r),
    (fun x l r => by rw [keep x r]; exact h.input x l r),fun z => arenaMove ch high (h.arena z)⟩

theorem Static.refl : Static s s :=
  ⟨.still rfl,fun _ _ _ => rfl,(fun _ _ _ => .inl rfl),id⟩

structure Context (root s : X86.State σ) (key : Option Bytes) (book : History.State) : Prop where
  base : Base root s
  stack : 0x103ef1000 + 2312 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat + 40 ≤ 0x103ff0000
  staticData : Static root s
  erase : WritableRange s access accessSize
  keyHeld : KeyLive s key
  history : Data s book
  cold : Secure.ZeroArena root.external

theorem Context.move (c : Context root s key book) (ch : Binary.Change s t lo hi)
    (map : Mapped ServiceElf.image t) (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5)
    (low : dstEnd ≤ lo) (end_ : hi ≤ (stackPtr s + 40).toNat)
    (page : hi ≤ srcAddr.toNat ∨ srcEnd ≤ lo) :
    Context root t key book := by
  have same : stackPtr t = stackPtr s := sp
  exact ⟨c.base.move ch end_ sp bp,by rw [same]; exact c.stack,
    c.staticData.move ch (Nat.le_trans (by decide) low),c.erase.move ch,c.keyHeld.move (preserve ch (.inr low) page),
    c.history.move ch map (Nat.le_trans (by decide) low),c.cold⟩

theorem Context.path (c : Context root s key book) (path : Path s t i)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) : Context root t key book :=
  c.move (.still (lo := srcEnd) (hi := 0) path.mem) path.mapped sp bp
    (by decide) (Nat.zero_le _) (.inr (Nat.le_refl _))

theorem Context.stackWrite (c : Context root s key book) (ch : Binary.Change s t lo hi)
    (map : Mapped ServiceElf.image t) (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5)
    (low : srcEnd ≤ lo) (end_ : hi ≤ (stackPtr s + 40).toNat) :
    Context root t key book :=
  c.move ch map sp bp (Nat.le_trans (by decide) low) end_ (.inr low)

theorem Context.localPerm (c : Context root s key book) {n len : Nat}
    (inside : 40 + len ≤ n ∧ n ≤ 80) :
    DataReadable s (gpr s 5 + -BitVec.ofNat 64 n) len ∧
    DataWritable s (gpr s 5 + -BitVec.ofNat 64 n) len := by
  have valid : History.Machine.Writable (gpr s 5 + -BitVec.ofNat 64 n) len := by
    have := c.stack
    right
    rw [c.base.offset inside.2,History.Machine.addr _ _ (by omega)]
    omega
  exact ⟨c.history.layout.read (.inl valid),c.history.layout.write valid⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
