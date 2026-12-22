import Harness.Proofs.HighHttpDriver
import Harness.Proofs.HighHttpStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open Secure (globalEnd Point dataStart)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Guard : Prop := HighLines.ProtectedEqual ∧ HighLines.ProtectedSizeAbove

structure Passage (s t : Slot.CPU) : Prop where
  cert : CertWalk s t
  guarded : Guard → CleanProtectedWalk s t

theorem Passage.fixed {s t : Slot.CPU} (p : CleanProtectedWalk s t) : Passage s t :=
  ⟨(CleanProtectedWalk.forget p).walk,fun _ => p⟩

theorem Passage.join {s t u : Slot.CPU} (p : Passage s t) (q : Passage t u) : Passage s u :=
  ⟨p.cert.join q.cert,fun h => CleanProtectedWalk.join (p.guarded h) (q.guarded h)⟩

structure Engine where
  strict : Bool
  visit : Slot.CPU → List Bytes → Prop
  ordinary : ∀ {s u bs}, Passage s u → SameTransport s u → visit s bs → visit u bs
  line : ∀ {s : Slot.CPU} {ra : Word} {xs : Bytes} {k : Nat} {before : List Bytes},
    visit s before → [] ∉ before →
    Secure.Point s 0x21ee 19 [ra] → HighLines.Room strict s 5280 →
    ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    (∃ j, ra = pcAt j ∧ 0x1bda ≤ j ∧ j < 0x239d) →
    LineSpace s → ReadAhead s xs → metaCount s = k → k ≤ 65536 →
    ∃ u ans rest count bs, HighLines.LineReturn s u ra xs k ans rest count ∧
      Matches getLine xs k bs ans rest count ∧
      (ans.isSome → [] ∉ bs) ∧ visit u (bs.reverse ++ before)
  byte : ∀ {s : Slot.CPU} {ra : Word} {xs : Bytes} {before : List Bytes},
    visit s before → [] ∉ before →
    Secure.Point s 0x2345 13 [ra] → HighLines.Room strict s 5232 →
    ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    (∃ j, ra = pcAt j ∧ 0x1bda ≤ j ∧ j < 0x239d) →
    BlockSpace s → ReadAhead s xs →
    ∃ u b rest bs, HighLines.ByteReturn s u ra xs b rest ∧ OneByte xs bs b rest ∧
      (b.isSome → [] ∉ bs) ∧ visit u (bs.reverse ++ before)

def Execution : Prop :=
  ∀ (d : Engine) {s : Slot.CPU}, d.visit s [] → ResponseInput s (pcAt 0x1bd6) →
    (d.strict = true → stackPtr s = 0x103fef978) →
    ∃ u bs, d.visit u bs.reverse ∧ Result s u (Http.response bs) ∧ AllBlocksUsed bs

def Driver.engine (d : Driver) : Engine where
  strict := false
  visit := d.visit
  ordinary := fun p => d.ordinary p.cert
  line := fun v clean pt _ => d.line v clean pt
  byte := fun v clean pt _ => d.byte v clean pt

theorem Execution.parser (run : Execution) : Parser := by
  intro d s start input
  exact run d.engine (s := s) start input (by intro eq; cases eq)

attribute [local instance] SiteScope.noFill

structure Origin where
  driver : Engine
  before : List Bytes

variable {env : Origin} {s t u : Slot.CPU} {bs ds : List Bytes}

def Origin.more (env : Origin) (bs : List Bytes) : Origin :=
  ⟨env.driver,bs.reverse ++ env.before⟩

theorem Origin.more_append (env : Origin) (bs ds : List Bytes) :
    env.more (bs ++ ds) = (env.more bs).more ds := by
  simp only [more,List.reverse_append,List.append_assoc]

def Present (env : Origin) (s : Slot.CPU) : Prop := env.driver.visit s env.before

structure Ready (env : Origin) (s : Slot.CPU) : Prop where
  atSite : Present env s
  clean : [] ∉ env.before
  room : HighLines.Room env.driver.strict s 5288

def Progress (env : Origin) (s t : Slot.CPU) (bs : List Bytes) : Prop :=
  Present env s → Present (env.more bs) t

theorem Progress.join (h : Progress env s t bs) (next : Progress (env.more bs) t u ds) :
    Progress env s u (bs ++ ds) := by
  intro first
  rw [Origin.more_append]
  exact next (h first)

theorem Progress.walk (h : Passage s t) (same : SameTransport s t) :
    Progress env s t [] := fun here => env.driver.ordinary h same here

variable {root : Slot.CPU} {ra : Word}
    {i j n k lo hi : Nat} {xs ys raw : Bytes} {ans : Option Bytes}
    {pos : Nat} {written part : Bytes}

structure Fragment (env : Origin) (s t : Slot.CPU) (j : Nat) (bs : List Bytes)
    (pos : Nat := 0) (written : Bytes := []) : Prop where
  path : Progress env s t bs
  here : FrameAt t j
  sp : stackPtr t = stackPtr s
  delta : ResponseDelta s t ((stackPtr s).toNat+56)
  writes : RawWrites s t pos written

theorem Ready.move (h : Ready env s) (p : Fragment env s t j bs pos written) (ok : [] ∉ bs) :
    Ready (env.more bs) t := by
  refine ⟨p.path h.atSite,?_,HighLines.roomEq h.room p.sp⟩
  simp only [Origin.more,List.mem_append,List.mem_reverse]
  exact fun bad => bad.elim ok h.clean

theorem Fragment.joinWrites {a b : Nat} {xs ys : Bytes}
    (h : Fragment env s t i bs a xs) (q : Fragment (env.more bs) t u j ds b ys)
    (w : RawWrites s u pos written) : Fragment env s u j (bs ++ ds) pos written := by
  have d := q.delta
  rw [h.sp] at d
  exact ⟨h.path.join q.path,q.here,q.sp.trans h.sp,h.delta.join d,w⟩

theorem Fragment.then (h : Fragment env s t i bs pos written) (q : Fragment (env.more bs) t u j ds) :
    Fragment env s u j (bs ++ ds) pos written :=
  h.joinWrites q (h.writes.after q.writes)

theorem Fragment.prepend (h : Fragment (env.more bs) t u j ds pos written) (q : Fragment env s t i bs) :
    Fragment env s u j (bs ++ ds) pos written :=
  q.joinWrites h (q.writes.before h.writes)

theorem Fragment.concat (h : Fragment env s t i bs pos written)
    (q : Fragment (env.more bs) t u j ds (pos+written.length) part) :
    Fragment env s u j (bs ++ ds) pos (written ++ part) :=
  h.joinWrites q (h.writes.concat q.writes)

theorem Fragment.emptyAt (h : Fragment env s t i bs) (pos : Nat) : Fragment env s t i bs pos [] :=
  ⟨h.path,h.here,h.sp,h.delta,.empty h.writes.same⟩

theorem Fragment.after (h : Fragment env s t i bs pos written) (q : Fragment (env.more bs) t u j []) :
    Fragment env s u j bs pos written := by simpa using h.then q

theorem Fragment.pure (h : FrameAt s i) (p : ProtectedPath s t j)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) : Fragment env s t j [] :=
  ⟨Progress.walk (.fixed p.safe) (fun _ _ => by rw [p.mem]),h.path p.forget sp bp,sp,
    ⟨.still p.mem,.same p.mem,fun _ _ _ => by rw [p.mem],Secure.flags_same p.mem⟩,
    .empty (fun _ _ => by rw [p.mem])⟩

theorem Fragment.later (h : Fragment env s t i bs pos written) (p : ProtectedPath t u j)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5) : Fragment env s u j bs pos written :=
  h.after (.pure h.here p sp bp)

structure Resolution (env : Origin) (s t : Slot.CPU) (bs : List Bytes)
    (raw : Bytes) (pos : Nat := 0) (written : Bytes := []) : Prop where
  step : Fragment env s t 0x2164 bs pos written
  bytes : Resident t.external rawPtr raw
  ret : dword t 13 = BitVec.ofNat 32 raw.length

theorem Resolution.prepend (h : Resolution (env.more bs) t u ds raw pos written) (q : Fragment env s t i bs) :
    Resolution env s u (bs ++ ds) raw pos written := ⟨h.step.prepend q,h.bytes,h.ret⟩

theorem Resolution.concat (h : Resolution (env.more bs) t u ds raw (pos+written.length) part)
    (q : Fragment env s t i bs pos written) :
    Resolution env s u (bs ++ ds) raw pos (written ++ part) :=
  ⟨q.concat h.step,h.bytes,h.ret⟩

theorem Resolution.emptyAt (h : Resolution env s t bs raw) (pos : Nat) :
    Resolution env s t bs raw pos [] := ⟨h.step.emptyAt pos,h.bytes,h.ret⟩

theorem Resolution.beforeWrites (h : Resolution (env.more bs) t u ds raw) (q : Fragment env s t i bs pos written) :
    Resolution env s u (bs ++ ds) raw pos written := ⟨q.then h.step,h.bytes,h.ret⟩

theorem Fragment.fail (h : Fragment env s t 0x2164 bs pos written) (zero : gpr t 13 = 0) :
    Resolution env s t bs [] pos written :=
  ⟨h,by intro j lt; simp at lt,by rw [dword,zero]; rfl⟩

theorem Fragment.reject (h : Fragment env s t 0x2161 bs pos written) : ∃ u, Resolution env s u bs [] pos written := by
  have p := h.here.point.here
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start p).edit (op := op2161 p.wide) 0x2164 13
    ((dword t 13 ^^^ dword t 13).setWidth 64) (pinned2161 p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at gu
  exact ⟨u,(h.later pu (by change gpr u 4 = _; rw [gu]; rfl) (by rw [gu]; rfl)).fail
    (by rw [gu]; rfl)⟩

theorem Resolution.finish (p : ResponseInput root (pcAt 0x1bd6))
    (q : ResponseStack root s (pcAt 0x1bd6))
    (h : Resolution env s t bs (Http.response bs) 0 written) :
    ∃ u, Progress env s u bs ∧ Result root u (Http.response bs) := by
  have fr := h.step
  have height := q.height p.point.high
  have d := fr.delta
  have dist := q.distance
  have upper := q.frame.2.move d.change (by omega)
  rw [← fr.sp] at upper
  obtain ⟨u,walk,r⟩ := leaveFrame fr.here.point.here (by rw [fr.sp]; exact q.rsp)
    (by rw [fr.sp]; exact q.frame.1) upper p.limit (by decide) (by decide)
  have prev := (q.frameAt p).2.response (by decide)
  have final := (prev.join (d.widen (by omega))).join
    (show ResponseDelta t u (stackPtr root).toNat from
      ⟨.still r.same,.same r.same,fun _ _ _ => by rw [r.same],Secure.flags_same r.same⟩)
  refine ⟨u,fun first => env.driver.ordinary (.fixed walk) (fun _ _ => by rw [r.same]) (fr.path first),
    r.ready,r.target,r.rsp,r.saved,final,?_,by rw [r.same]; exact h.bytes,Http.response_bound _⟩
  rw [dword,r.result,Http.Cpu.low32,h.ret]

theorem entered (p : ResponseInput root (pcAt 0x1bd6))
    (walk : ProtectedWalk root s) (frame : ResponseStack root s (pcAt 0x1bd6))
    (a : Present env root) (clean : [] ∉ env.before)
    (stack : env.driver.strict = true → stackPtr root = 0x103fef978) : Ready env s := by
  have dist := frame.distance
  have high : globalEnd + 264 ≤ (stackPtr root).toNat := p.point.high
  have same : SameTransport root s := .above frame.delta (by
    have below : _root_.Harness.Spec.ServiceSecurity.deadlineAddr.toNat ≤ globalEnd := by decide
    omega)
  refine ⟨env.driver.ordinary (.fixed walk) same a,clean,?_⟩
  unfold HighLines.Room
  split
  · rename_i strict
    have sp : stackPtr s = 0x103fef910 := by
      have h := frame.rsp.trans (stack strict)
      have sub := congrArg (fun x : Word => x - 48 - 56) h
      change stackPtr s + 56 + 48 - 48 - 56 = (0x103fef978 : Word) - 48 - 56 at sub
      rw [BitVec.add_sub_cancel,BitVec.add_sub_cancel] at sub
      exact sub
    rw [sp]
    decide
  · trivial

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
