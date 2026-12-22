import Harness.Proofs.HighProjectAdvance
import Harness.Proofs.HighItemSpec
import Harness.Proofs.HighEmitOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Projection (Slots project complete edge)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

variable [Separate σ] [StackModel σ]

theorem noRecords (exit : HighEpilogue) (p : At s t 0x3e80 tab seen []) : Reject s := by
  obtain ⟨a,ha,ga⟩ := x3e80 (CertCursor.start (p.site emitFound)) (p.read 480 4 (by decide) (by decide))
  have val : memLoad t.external (gpr t 5 + (-480#64)) 32 = BitVec.ofNat 32 0 := by
    rw [p.bp]; exact p.batch.count
  rw [val,u32_widen (by decide)] at ga
  obtain ⟨c,hc,gc,fc⟩ := x3e86 ha
  obtain ⟨d,hd,gd⟩ := x3e88 hc
  have num : dword a 0 = BitVec.ofNat 32 0 := by rw [dword,ga]; exact u32_narrow
  rw [fc,num] at hd
  have pd := p.toChecked.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl)
  exact Checked.rejectProjection exit pd (by rw [dword,gd,gc,ga]; exact p.zero)

theorem finish (exit : HighEpilogue) (p : At s t 0x3e80 tab seen items) (input : Input s raw)
    (h : Slots s t.external raw tab a i cnt total chunks) (le : ¬ i < (tab.row a).next)
    (eq : project tab (Controller.owner .primeCounting).model =
        (if items ≠ [] then some (a,items) else none)) : Projected s tab raw chunks := by
  by_cases ok : items ≠ []
  · rw [ite_eq_left ok] at eq
    obtain ⟨full,sz⟩ := h.tally.finish le eq
    have := p.table.bound
    have := p.table.top a h.pos h.live
    have := h.bound
    rw [Projected,eq]
    exact ⟨t,⟨p.toChecked.toInReply,p.rows,p.zero,h.pins.out,p.batch,
      ⟨input.positive,input.bound,input.source,input.len,h.pins.source,h.pins.count,h.pins.root,
        h.amount.trans sz,p.batch.size,(p.table.link a h.pos h.live).next,by omega,by omega,full⟩,ok⟩,p.cert⟩
  · rw [ite_eq_right ok] at eq
    rw [Projected,eq]
    have z : items = [] := Classical.byContradiction ok
    subst items
    exact noRecords exit p

theorem loop_run (exit : HighEpilogue) (one : HighItem) {fuel : Nat} (p : At s t 0x39a6 tab seen items)
    (h : Slots s t.external raw tab a i cnt total chunks)
    (pos : 0 < i) (lt : i < (tab.row a).next) (budget : fuel + cnt = 128)
    (input : Input s raw) (eq : project tab (Controller.owner .primeCounting).model =
      complete a (Projection.loop tab (tab.row a).next fuel i seen items)) :
    Projected s tab raw chunks := by
  induction fuel generalizing t i cnt seen items total with
  | zero =>
    obtain ⟨u,pu,_⟩ := countGuard p h.step (by omega)
    rw [show cnt = 128 by omega,beq_self_eq_true] at pu
    rw [Projected,eq,Projection.loop]
    exact Checked.rejectProjection exit pu.toChecked pu.zero
  | succ fuel ih =>
    have bound : cnt < 128 := by omega
    obtain ⟨b,pb,mem⟩ := countGuard p h.step (by omega)
    rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt bound)] at pb
    have hb : Slots s b.external raw tab a i cnt total chunks := mem.symm ▸ h
    have idx := Nat.lt_of_lt_of_le lt (p.table.top a h.pos h.live)
    have run := one pb.forget hb.index pos idx pb.safe pb.cert
    rw [Projection.loop] at eq
    cases step : Projection.item tab i seen items with
    | none =>
      rw [step] at eq run
      rw [Projected,eq]
      exact run
    | some pair =>
      obtain ⟨fresh,more⟩ := pair
      rw [step] at eq run
      obtain ⟨c,pc,ch,cert⟩ := run
      obtain ⟨u,z,pu,hu⟩ := backEdge (At.wrap pc pb.safe cert)
        (hb.move p.args ch pb.table) bound pos lt
      change project tab (Controller.owner .primeCounting).model = complete a
        (if (tab.row i).next < (tab.row a).next then
          Projection.loop tab (tab.row a).next fuel (tab.row i).next fresh more else some more) at eq
      unfold edge at pu
      by_cases next : (tab.row i).next < (tab.row a).next
      · rw [ite_eq_left next] at pu eq
        exact ih pu hu (Nat.lt_trans pos (p.table.link i pos idx).step) next (by omega) eq
      · rw [ite_eq_right next] at pu eq
        apply finish exit pu input hu next
        rw [eq]
        by_cases ok : more ≠ []
        · simp only [complete,bind,Option.bind_some,guard,ite_eq_left ok]; rfl
        · simp only [complete,bind,Option.bind_some,guard,ite_eq_right ok]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
