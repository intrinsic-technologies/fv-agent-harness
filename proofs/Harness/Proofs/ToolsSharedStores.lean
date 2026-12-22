import Harness.Proofs.ToolsSharedLedger

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}
variable {tool : Tool} {d : ObjData} {st pc : Nat} {v second value : Bool}

theorem keepSlot (p : ParserSite s tool) {i n : Nat} {z : BitVec n}
    (c : Changed m m' P) (hi : i ≤ 120) (small : n ≤ 64)
    (off : ∀ j, (stackPtr s).toNat ≤ j+8+i → j+8+i < (stackPtr s).toNat+n/8 → ¬ P j)
    (stored : memLoad m (slot s i) n = z) : memLoad m' (slot s i) n = z := by
  have := p.slot hi
  have := p.low
  have := p.high
  exact (c.load _ _ (by omega) (fun j lo up => off j (by omega) (by omega))).trans stored

theorem Ledger.putCur (p : ParserSite s tool) (h : Ledger s tool 0 d m)
    : Ledger s tool 1 d (memStore m (slot s 56) (objCur s d.rest)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 56) (by decide)
  have c := change m (slot s 56) (objCur s d.rest) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun _ => h.blank (by decide)⟩

theorem Ledger.putLast (p : ParserSite s tool) (h : Ledger s tool 1 d m)
    : Ledger s tool 2 d (memStore m (slot s 48) (objEnd s)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 48) (by decide)
  have c := change m (slot s 48) (objEnd s) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun _ => h.blank (by decide)⟩

theorem Ledger.putVal (p : ParserSite s tool) (h : Ledger s tool 2 d m)
    : Ledger s tool 3 d (memStore m (gpr s 9) (0#8)) := by
  have := p.low
  have := p.high
  rw [p.val]
  have target : (0x100030210 : Word).toNat = 0x100030210 := rfl
  have c := change m 0x100030210 (0#8) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    by rw [h.blank (by decide)]; exact fun _ => ⟨(h.mem p).put _ 0 (.inl (by omega)),by decide⟩,
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun _ => h.blank (by decide)⟩

theorem Ledger.putSecond (p : ParserSite s tool) (h : Ledger s tool 3 d m)
    : Ledger s tool 4 d (memStore m (gpr s 8) (0#8)) := by
  have := p.low
  have := p.high
  rw [p.second]
  have target : (0x100040220 : Word).toNat = 0x100040220 := rfl
  have c := change m 0x100040220 (0#8) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun h => False.elim (by omega),
    by rw [h.blank (by decide)]; exact fun _ => ⟨(h.mem p).put _ 0 (.inl (by omega)),by decide⟩,
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun _ => h.blank (by decide)⟩

theorem Ledger.putFirst (p : ParserSite s tool) (h : Ledger s tool 4 d m)
    : Ledger s tool 5 d (memStore m (gpr s 1) (0#8)) := by
  have := p.low
  have := p.high
  rw [p.first]
  have target : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have c := change m 0x10002c0d0 (0#8) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    by rw [h.blank (by decide)]; exact fun _ => ⟨(h.mem p).put _ 0 (.inl (by omega)),by decide⟩,
    fun _ => (h.second (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega)⟩

theorem Ledger.putSaveS (p : ParserSite s tool) (h : Ledger s tool 5 d m)
    : Ledger s tool 6 d (memStore m (slot s 104) (gpr s 8)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 104) (by decide)
  have c := change m (slot s 104) (gpr s 8) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun _ => (h.first (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c0d0 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.second (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega)⟩

theorem Ledger.putSaveV (p : ParserSite s tool) (h : Ledger s tool 6 d m)
    : Ledger s tool 7 d (memStore m (slot s 112) (gpr s 9)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 112) (by decide)
  have c := change m (slot s 112) (gpr s 9) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun _ => (h.first (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c0d0 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.second (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveS (by decide)),
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega)⟩

theorem Ledger.putSaveK (p : ParserSite s tool) (h : Ledger s tool 7 d m)
    : Ledger s tool 8 d (memStore m (slot s 120) (primaryAddr tool)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 120) (by decide)
  have c := change m (slot s 120) (primaryAddr tool) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun _ => (h.first (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c0d0 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.second (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveS (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveV (by decide)),
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega)⟩

theorem Ledger.putSaveF (p : ParserSite s tool) (h : Ledger s tool 8 d m)
    : Ledger s tool 9 d (memStore m (slot s 96) (gpr s 1)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 96) (by decide)
  have c := change m (slot s 96) (gpr s 1) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun _ => (h.first (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c0d0 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.second (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveS (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveV (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveK (by decide)),
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega),
    fun h => False.elim (by omega)⟩

theorem Ledger.putSaveW (p : ParserSite s tool) (h : Ledger s tool 9 d m)
    : Ledger s tool 10 d (memStore m (slot s 64) (wanted tool)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 64) (by decide)
  have c := change m (slot s 64) (wanted tool) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  refine ⟨h.writes.trans all,h.keepInput p all,h.size,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide)),
    fun _ => (h.first (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c0d0 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.second (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => (h.val (by decide)).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveS (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveV (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveK (by decide)),
    fun _ => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveF (by decide)),
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun h => False.elim (by omega)⟩

theorem Ledger.putCursor (p : ParserSite s tool) (h : Ledger s tool st d m)
    (eq : d.rest = xs ++ ys) : Ledger s tool st {d with rest := ys} (memStore m (slot s 56) (objCur s ys)) := by
  have := p.low
  have := p.high
  have := p.slot (i := 56) (by decide)
  have c := change m (slot s 56) (objCur s ys) (by omega)
  have all := c.widen (Q := ObjectArea s) (by unfold SpanAt ObjectArea; intros; omega)
  have len := h.size
  rw [eq,List.length_append] at len
  refine ⟨h.writes.trans all,h.suffix p all eq,by change ys.length ≤ _; omega,
    keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) h.tag,
    fun _ => (h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide),
    fun w => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last w),
    fun w => (h.first w).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c0d0 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun w => (h.second w).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100040220 ≤ j → j < 0x100040220 + 256 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun w => (h.val w).keep c (by decide) (by unfold SpanAt; change ∀ j, 0x100030210 ≤ j → j < 0x100030210 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    h.temp.keep c (by decide) (by unfold SpanAt; change ∀ j, 0x10000c0c0 ≤ j → j < 0x10000c0c0 + 65537 → ¬ (_ ≤ j ∧ j < _ + _); intros; omega),
    fun w => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveS w),
    fun w => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveV w),
    fun w => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveK w),
    fun w => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveF w),
    fun w => keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.saveW w),
    h.blank⟩

end JobChannel.HTTPS.Agent.ToolsShared
