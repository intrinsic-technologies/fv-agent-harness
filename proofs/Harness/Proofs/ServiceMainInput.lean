import Harness.Proofs.ServiceMainLocal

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
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}
variable {p : ByteArray} {v : Clock.Reading}

def blocked (key : Option Bytes) (began : Nat) := !key.isSome || (began == 0)

structure Bound (loop : Main.Loop) : Prop where
  budget : loop.remaining ≤ allowance
  turns : loop.turn + loop.remaining ≤ allowance

structure Header (root s : X86.State σ) (key : Option Bytes) (loop : Main.Loop) : Prop where
  ctx : Context root s key loop.history
  bound : Bound loop
  budget : (dword s 12).toNat = loop.remaining
  time : (gpr s 9).toNat = loop.began
  turn : (dword s 10).toNat = loop.turn
  unavailable : low s 13 = flagByte (blocked key loop.began)
  cap : dword s 14 = 4096
  query : gpr s 15 = 0x100de7db0

structure Body (root s : X86.State σ) (key : Option Bytes) (loop : Main.Loop) (n : Nat) :
    Prop where
  ctx : Context root s key loop.history
  bound : Bound loop
  credit : (budget s).toNat = loop.remaining
  time : (gpr s 9).toNat = loop.began
  turn : (dword s 10).toNat = loop.turn
  unavailable : flag s = flagByte (blocked key loop.began)
  cap : dword s 14 = 4096
  query : gpr s 15 = 0x100de7db0
  len : (dword s 12).toNat = n
  range : 0 < n ∧ n ≤ 0x200000

structure Prefix (port : Port) (s : X86.State σ) (xs : Bytes) : Prop where
  top : At s port.top
  index : xs.length = port.used s
  data : Resident s.external (port.base s) xs
  small : port.used s < (port.limit s).toNat

omit [DataModel σ] in
theorem Prefix.empty {port : Port} (h : At s port.top) (zero : port.used s = 0)
    (pos : 0 < (port.limit s).toNat) : Prefix port s [] :=
  ⟨h,zero.symm,(by intro i lt; cases lt),by rw [zero]; exact pos⟩

theorem Prefix.more {port : Port} (h : Prefix port s xs)
    (r : Port.Result env port s a b t bs) (pos : bs.length ≠ 0)
    (read : port.fd = 0) (safe : port.Safe s) (more : (xs ++ bs).length < (port.limit s).toNat) :
    Prefix port t (xs ++ bs) := by
  obtain ⟨ix,_,data⟩ := r.read read safe.1 h.small h.index h.data
  have lt : port.used t < (port.limit t).toNat := by rw [←ix,r.limit]; exact more
  have next := r.atNext
  rw [r.used,r.limit] at lt
  rw [Port.next,ite_eq_right pos,ite_eq_left lt] at next
  exact ⟨next,ix,data,by rw [r.used,r.limit]; exact lt⟩

theorem Prefix.done {port : Port} (h : Prefix port s xs)
    (r : Port.Result env port s a b t bs) (pos : bs.length ≠ 0)
    (read : port.fd = 0) (safe : port.Safe s)
    (done : ¬(xs ++ bs).length < (port.limit s).toNat) :
    At t port.done ∧ (xs ++ bs).length = (port.limit s).toNat ∧
    Resident t.external (port.base t) (xs ++ bs) := by
  obtain ⟨ix,le,data⟩ := r.read read safe.1 h.small h.index h.data
  have eq := r.limit
  rw [eq] at le
  exact ⟨r.complete pos (by rw [eq]; omega),by omega,data⟩

theorem Header.read (h : Header root s key loop)
    (r : Port.Result env .requestHead s a b t bs) (lt : Port.requestHead.used s < 5) :
    Header root t key loop := by
  refine ⟨h.ctx.readHead r lt,h.bound,?_,?_,?_,?_,?_,?_⟩
  · rw [r.fixed.dword 12 (by decide),h.budget]
  · rw [r.fixed 9 (by decide),h.time]
  · rw [r.fixed.dword 10 (by decide),h.turn]
  · rw [low,r.fixed 13 (by decide)]; exact h.unavailable
  · exact (r.fixed.dword 14 (by decide)).trans h.cap
  · exact (r.fixed 15 (by decide)).trans h.query

theorem Body.safe (h : Body root s key loop n) : Port.requestData.Safe s :=
  querySafe h.query (by rw [h.len]; exact h.range.2)

theorem Body.read (h : Body root s key loop n)
    (r : Port.Result env .requestData s a b t bs)
    (lt : Port.requestData.used s < (dword s 12).toNat) : Body root t key loop n := by
  obtain ⟨ctx,_⟩ := h.ctx.readBody r h.query lt (by rw [h.len]; exact h.range.2)
  have bp := r.fixed 5 (by decide)
  have ch := r.change
  rw [ite_eq_left (by rfl : Port.requestData.fd = 0)] at ch
  have delta := asDelta ch r.atNext.mapped
  have ptr : (Port.requestData.base s).toNat = 0x100de7db0 := by
    change (gpr s 15).toNat = _; rw [h.query]; rfl
  have size := h.range.2
  have len := h.len
  have bound := r.room.1
  have addr := History.Machine.addr (Port.requestData.base s) (Port.requestData.used s) (by omega)
  have high := h.ctx.stack
  refine ⟨ctx,h.bound,?_,?_,?_,?_,r.ready,(r.fixed _ (by decide)).trans h.query,?_,h.range⟩
  · have off := h.ctx.address (d := 52) (by decide)
    rw [budget,bp,delta.load _ _ (by omega) (by intro j ge lim; omega)]
    exact h.credit
  · rw [r.fixed 9 (by decide),h.time]
  · rw [r.fixed.dword 10 (by decide),h.turn]
  · have off := h.ctx.address (d := 41) (by decide)
    rw [flag,bp,delta.load _ _ (by omega) (by intro j ge lim; omega)]
    exact h.unavailable
  · rw [r.fixed.dword 12 (by decide),h.len]

end JobChannel.HTTPS.Agent.ServiceElf.Code
