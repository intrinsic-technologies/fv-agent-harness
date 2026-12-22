import Kernel.Proofs.UserInstrEvex

namespace Kernel.Proofs.Direct.UserInstr.Prefix
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def Legacy (s : BusCpu) (c : Instruction_Context) : Prop :=
  Context s c ∧ c.operand_size = scanOperandSize c ∧ c.address_size = scanAddressSize c

variable [inst : Bindings]

def Mapped (s : BusCpu) : Result Scan → Prop
  | .error e => Fault e ∨ e = ud
  | .ok (c,m,ip,x) => (Legacy s c ∧ ((x == 15) = false → Seen s ip x)) ∨
      (m ≠ .Map_Legacy_0 ∧ m ≠ .Map_Legacy_1)

def Maps (i : Fin 16) (s : BusCpu) (n : Nat) (a : PM Scan) : Prop :=
  ∃ r j, Mapped s r ∧ ∀ z, Variant i s z →
    a.run (afterFetches z n) = some (r,afterFetches z j)

variable {i : Fin 16} {s : BusCpu} {n : Nat} {α : Type}

private theorem Maps.done (d : Scan) (ok : Mapped s (.ok d)) :
    Maps i s n (pure d) := ⟨.ok d,n,ok,fun _ _ => rfl⟩

private theorem Maps.branch (p : Prop) [Decidable p] (a b : PM Scan)
    (yes : Maps i s n a) (no : Maps i s n b) : Maps i s n (if p then a else b) := by
  split <;> assumption

private theorem Maps.step (a : SM α) (k : α → PM Scan) (x : α)
    (run : ∀ z, Variant i s z → a.run (afterFetches z n) = (.ok x,afterFetches z n))
    (next : Maps i s n (k x)) : Maps i s n (Runtime.liftTotal a >>= k) := by
  obtain ⟨r,j,ok,rest⟩ := next
  exact ⟨r,j,ok,fun z v => (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans (rest z v)⟩

private theorem Maps.add (ip : Addr) (off : Int) (k : Addr → PM Scan)
    (next : Maps i s n (k (BitVec.add ip (BitVec.ofInt 64 off)))) :
    Maps i s n (liftM (Std.Bits.Add_int (n := 64) ip off) >>= k) := by
  obtain ⟨r,j,ok,rest⟩ := next
  exact ⟨r,j,ok,fun z v =>
    (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip off)) _
      (value := BitVec.add ip (BitVec.ofInt 64 off)) rfl).trans (rest z v)⟩

private theorem Maps.reads (a : SM α) (k : α → PM Scan)
    (read : Reads i s n a) (next : ∀ x j, Maps i s j (k x)) :
    Maps i s n (Runtime.liftTotal a >>= k) := by
  obtain ⟨r,j,f,run⟩ := read
  cases r with
  | error e =>
    refine ⟨.error e,j,Or.inl (f e rfl),?_⟩
    intro z v
    exact partialSpecM_bind_run_error _ _ (congrArg some (run z v))
  | ok x =>
    obtain ⟨out,l,g,rest⟩ := next x j
    exact ⟨out,l,g,fun z v => (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans (rest z v)⟩

private theorem Maps.readsUd (a : SM α) (k : α → PM Scan)
    (read : ReadsUd i s n a) (next : ∀ x j, Maps i s j (k x)) :
    Maps i s n (Runtime.liftTotal a >>= k) := by
  obtain ⟨r,j,f,run⟩ := read
  cases r with
  | error e =>
    refine ⟨.error e,j,f e rfl,?_⟩
    intro z v
    exact partialSpecM_bind_run_error _ _ (congrArg some (run z v))
  | ok x =>
    obtain ⟨out,l,g,rest⟩ := next x j
    exact ⟨out,l,g,fun z v => (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans (rest z v)⟩

private theorem Maps.extended (a : SM ExtResult) (k : ExtResult → PM Scan)
    (read : Ext i s n a) (next : ∀ c m, m ≠ .Map_Legacy_0 ∧ m ≠ .Map_Legacy_1 →
      Maps i s n (k (c,m))) : Maps i s n (Runtime.liftTotal a >>= k) := by
  obtain ⟨r,f,run⟩ := read
  cases r with
  | error e =>
    refine ⟨.error e,n,Or.inr (show e = ud from f),?_⟩
    intro z v
    exact partialSpecM_bind_run_error _ _ (congrArg some (run z v))
  | ok x =>
    obtain ⟨c,m⟩ := x
    exact Maps.step _ _ _ run (next c m f)

private theorem Maps.start (a : PM Raw) (k : Raw → PM Scan) (h : Scans i s a)
    (next : ∀ c x off j, Context s c → Seen s (BitVec.add s.RIP (BitVec.ofInt 64 off)) x →
      Maps i s j (k (c,x,off))) :
    Maps i s 0 (a >>= k) := by
  obtain ⟨r,j,f,run⟩ := h
  cases r with
  | error e =>
    refine ⟨.error e,j,Or.inl (show Fault e from f),?_⟩
    intro z v
    rw [afterFetches_zero]
    exact partialSpecM_bind_run_error _ _ (run z v)
  | ok x =>
    obtain ⟨c,b,off⟩ := x
    obtain ⟨out,l,g,rest⟩ := next c b off j f.1 f.2.2.2
    refine ⟨out,l,g,?_⟩
    intro z v
    rw [afterFetches_zero]
    exact (partialSpecM_bind_run _ _ (run z v)).trans (rest z v)

theorem maps (mode : Mode s) (env : Walk.PlatformControls inst) (xcr : s.XCR0 = 1)
    (mem : Bytes i s) : Maps i s 0 (Decode_Prefixes s.RIP) := by
  unfold Decode_Prefixes
  refine Maps.start _ _ (scan mode mem) ?_
  intro c x off j ctx seen
  refine Maps.step _ _ (scanAddressSize c) (fun _ _ => addressSize_scan c ctx.1.1 _) ?_
  refine Maps.add _ _ _ ?_
  refine Maps.readsUd _ _ ?_ ?_
  · dsimp only
    rw [ctx.1.1]
    exact mem.extended env _ _
  rintro ⟨has,b,d,e⟩ l
  refine Maps.branch _ _ _ ?_ (Maps.branch _ _ _ ?_ (Maps.branch _ _ _ ?_
    (Maps.branch _ _ _ ?_ ?_)))
  · refine Maps.extended _ _ (evex mode env _ b d e) ?_
    intro c' m other
    refine Maps.add _ _ _ (Maps.add _ _ _ (Maps.add _ _ _ ?_))
    exact .done _ (Or.inr other)
  · refine Maps.extended _ _ (vex3 mode _ b d) ?_
    intro c' m other
    refine Maps.add _ _ _ (Maps.add _ _ _ (Maps.add _ _ _ ?_))
    exact .done _ (Or.inr other)
  · refine Maps.extended _ _ (vex2 mode _ b) ?_
    intro c' m other
    refine Maps.add _ _ _ (Maps.add _ _ _ (Maps.add _ _ _ ?_))
    exact .done _ (Or.inr other)
  · refine Maps.extended _ _ (rex2 xcr _ b) ?_
    intro c' m other
    refine Maps.add _ _ _ (Maps.add _ _ _ (Maps.add _ _ _ ?_))
    exact .done _ (Or.inr other)
  · let a := {c with address_size := scanAddressSize c}
    refine Maps.step _ _ (scanOperandSize a)
      (fun _ v => operandSize_scan a ctx.1 _ (mode.after v l)) ?_
    refine Maps.add _ _ _ ?_
    cases hx : (x == 15) with
    | false =>
      let ip := BitVec.add s.RIP (BitVec.ofInt 64 off)
      refine Maps.step _ _ (.Map_Legacy_0,ip) (fun _ _ => decodeLegacyMap_run_legacy0 _ _ hx _) ?_
      exact .done _ (.inl ⟨⟨ctx,rfl,rfl⟩,fun _ => seen⟩)
    | true =>
      refine Maps.reads _ _ (mem.legacyMap _ _) ?_
      rintro ⟨m,ip⟩ u
      exact .done _ (.inl ⟨⟨ctx,rfl,rfl⟩,fun bad => (Bool.false_ne_true (bad.symm.trans hx)).elim⟩)

end Kernel.Proofs.Direct.UserInstr.Prefix
