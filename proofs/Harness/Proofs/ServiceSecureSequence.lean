import Harness.Proofs.ServiceSecureSetup
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable {ops more : List SetupOp} {es fs : List (Event σ)}

theorem Matched.join (h : Matched ops es) (g : Matched more fs) :
    Matched (ops ++ more) (es ++ fs) := by
  induction h with
  | nil => exact g
  | cons op s t a b _ ih => exact .cons op s t a b ih

namespace Setup

structure State (s : X86.State σ) (i : Nat) : Prop extends Point s i 8 [] where
  access : StartAccess s
  bx : gpr s 3 = 0
  mac : gpr s 14 = accessAddr
  bp : gpr s 5 = stackPtr s + 64
  room : WritableRange s (stackPtr s) 6
  one : DataWritable s (stackPtr s) 8
  two : DataWritable s (stackPtr s + 8) 8
  three : DataWritable s (stackPtr s + 16) 8
  fit : (stackPtr s).toNat + 24 < 2^64

structure Saved (s t : X86.State σ) : Prop where
  delta : Delta s t ((stackPtr s).toNat+24)
  sp : stackPtr t = stackPtr s
  flags : SameFlags s t

theorem Saved.join (h : Saved s t) (g : Saved t u) : Saved s u :=
  ⟨h.delta.join (h.sp ▸ g.delta),g.sp.trans h.sp,h.flags.then g.flags⟩

theorem Saved.same (eq : t.external = s.external) (sp : stackPtr t = stackPtr s) :
    Saved s t := ⟨.same eq,sp,flags_same eq⟩

theorem Saved.stable (d : Delta s t (stackPtr s).toNat) (sp : stackPtr t = stackPtr s)
    (flags : SameFlags s t) : Saved s t := ⟨d.widen (by omega),sp,flags⟩

structure Success (env : Environment σ) (s t : X86.State σ) (ops : List SetupOp) : Prop
    extends Saved s t where
  path : ∃ es, Mixed env s t es ∧ Matched ops es

theorem Success.join (h : Success env s t ops) (g : Success env t u more) :
    Success env s u (ops ++ more) := by
  obtain ⟨_,a,b⟩ := h.path
  obtain ⟨_,c,d⟩ := g.path
  exact ⟨h.toSaved.join g.toSaved,_,a.join c,b.join d⟩

theorem Success.walk (env : Environment σ) (w : Walk s t) (d : Saved s t) :
    Success env s t [] := ⟨d,[],.walk w,.nil⟩

def Abort (env : Environment σ) (s : X86.State σ) : Prop :=
  ∃ t, State t 0x1604 ∧ Saved s t ∧ ∃ es, Mixed env s t es

def Run (env : Environment σ) (s : X86.State σ) (j : Nat) (ops : List SetupOp)
    (extra : X86.State σ → Prop := fun _ => True) : Prop :=
  Abort env s ∨ ∃ t, State t j ∧ Success env s t ops ∧ extra t

variable {extra next : X86.State σ → Prop}

variable [Separate σ] {op : SetupOp}

theorem State.carry (p : State s i) (d : Saved s t) (r : ReadyToStep t)
    (ip : t.RIP = pcAt j) (bx : gpr t 3 = 0) (mac : gpr t 14 = gpr s 14)
    (bp : gpr t 5 = gpr s 5) : State t j := by
  have ch := d.delta.change
  refine ⟨⟨⟨p.toFrame.next ch (by decide),p.wide,r,ip,?_,trivial⟩,
    by rw [d.sp]; exact p.high,p.acc.next ch⟩,p.access.next d.delta.start,bx,mac.trans p.mac,
    by rw [bp,p.bp,d.sp],?_,?_,?_,?_,by rw [d.sp]; exact p.fit⟩
  · rw [d.sp]; exact p.bank.free.move ch
  · rw [d.sp]; exact p.room.move ch
  · rw [d.sp]; exact ch.write p.one
  · rw [d.sp]; exact ch.write p.two
  · rw [d.sp]; exact ch.write p.three

theorem State.advance (p : State s i) (h : Http.Cpu.Path s t j) (sp : gpr t 4 = gpr s 4)
    (bx : gpr t 3 = 0) (mac : gpr t 14 = gpr s 14) (bp : gpr t 5 = gpr s 5) :
    State t j := p.carry (.same h.mem sp) h.ready h.ip bx mac bp

theorem State.same (p : State s i) (h : Http.Cpu.Path s t j) (reg : gpr t = gpr s) :
    State t j := p.advance h (congrFun reg 4) ((congrFun reg 3).trans p.bx)
      (congrFun reg 14) (congrFun reg 5)

structure Applied (env : Environment σ) (s t : X86.State σ) (op : SetupOp) : Prop
    extends Saved s t where
  path : ∃ a, Mixed env s t [.external op.fn a t] ∧ op.input a
  kept : Kept s t
  name : op = .negotiated → ReturnedName t

omit [Separate σ] in
theorem Applied.ok (h : Applied env s t op) (yes : op.success t) : Success env s t [op] := by
  obtain ⟨a,go,args⟩ := h.path
  exact ⟨h.toSaved,_,go,.cons op a t args yes .nil⟩

omit [Separate σ] in
theorem Applied.failed (h : Applied env s t op) (p : State u 0x1604)
    (w : Walk t u) (d : Saved t u) : Abort env s := by
  obtain ⟨_,go,_⟩ := h.path
  exact ⟨u,p,h.toSaved.join d,_,go.append w⟩

theorem invoke (op : SetupOp) (p : State s i) (call : Pushed s t op.fn.pc (pcAt j))
    (limit : (pcAt j).toNat < 0x100100000)
    (run : ∀ a, Entry a op.fn → op.input a →
      ∃ u, ForeignReturn env op.fn a u ∧ (op = .negotiated → ReturnedName u))
    (input : StartAccess t → Binary.Change s t (stackPtr t).toNat ((stackPtr t).toNat+8) →
      globalEnd ≤ (stackPtr t).toNat → op.input t) :
    ∃ u, State u j ∧ Applied env s u op := by
  obtain ⟨q,d,w,dist⟩ := p.toPoint.push call
  have ent : Entry t op.fn := ⟨q.ready,q.rip,q.bank.used.1,by
    rw [q.bank.top]; exact Nat.lt_of_lt_of_le limit p.wide,q.top⟩
  have m := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at m
  have args := input (p.access.next d.start) m q.top
  obtain ⟨u,r,name⟩ := run t ent args
  have delta := d.join (r.delta.widen (by omega))
  have sp : stackPtr u = stackPtr s := by
    rw [r.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  have k := thenKept (singleKept call.keep) r.kept
  have saved := Saved.stable delta sp (w.then r.flags)
  exact ⟨u,p.carry saved r.ready (r.rip.trans q.bank.top) ((k 3 (by decide)).trans p.bx)
      (k 14 (by decide)) (k 5 (by decide)),saved,⟨t,Mixed.prepend (walk_one call.step)
        (.external q.rip r.event),args⟩,k,name⟩

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
