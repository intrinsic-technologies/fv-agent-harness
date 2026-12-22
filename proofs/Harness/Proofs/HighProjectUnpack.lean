import Harness.Proofs.HighProjectScan
import Harness.Proofs.HighProjectRootOps
import Harness.Proofs.ProcessService.HighUnpackInvoke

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
open Projection (Start Spans LiveSpans RootKept HasMask maskBounds)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem storeRoot (p : Start s t raw tab) (spans : Spans t.external tab raw chunks)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ∃ u, SavedRoot s u 0x379b tab raw chunks ∧ Seen u.external [] ∧
      gpr u 6 = frameAt s 480 ∧ dword u 7 = 1 := by
  obtain ⟨a,wa⟩ := x3784 (p.site rootFound) (p.localWrite 120 (by decide) (by decide))
  have start : InReply s t 0x3784 0 := ⟨p.toInReply,safe,walk⟩
  obtain ⟨pa,da,out⟩ := start.localPut 120 wa (by rw [p.bp]; rfl) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨b,wb⟩ := x3788 (pa.site rootFound) (pa.localWrite 104 (by decide) (by decide))
  obtain ⟨pb,db,count⟩ := pa.localPut 104 wb (by rw [pa.bp]; rfl) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨c,hc,gc⟩ := x378c (CertCursor.start (pb.site rootFound))
  obtain ⟨d,hd,gd⟩ := x3793 hc
  obtain ⟨u,hu,gu⟩ := x3798 hd
  have pu := pb.later hu (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc]; rfl)
  have := p.args.localNat 120 (by decide)
  have := p.args.localNat 104 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have ch : Changed t.external b.external (Spills s 16) :=
    (da.widen (by unfold SpanAt Spills; intros; omega)).trans
      (db.widen (by unfold SpanAt Spills; intros; omega))
  have away : TableAway (Spills s 16) := by unfold TableAway Spills; intros; omega
  have live : LiveSpans t.external tab raw chunks := fun a items _ _ => spans a items
  have names : Seen t.external [] := ⟨by decide,p.reset.id,fun i h => by cases h⟩
  refine ⟨u,⟨pu,hu.mem.symm ▸ p.table.move ch away,hu.mem.symm ▸ live.move p.table ch away,
    p.constants,?_,?_,?_,?_,?_⟩,hu.mem.symm ▸ names.transport ch (by unfold Spills; intros; omega),
    ?_,?_⟩
  · rw [gu,gd,gc,wb.regs,wa.regs]; exact p.base
  · rw [gu,gd,gc,wb.regs,wa.regs]; exact p.model
  · rw [gu,gd,gc,wb.regs,wa.regs]; exact p.rows
  · rw [hu.mem,db.load _ _ (by omega) (by unfold SpanAt; intros; omega),out,p.out]
  · rw [hu.mem,count,wa.regs,p.sizeReg]
  · rw [gu,gd,gc,pb.bp]; rfl
  · rw [dword,gu,gd]; rfl

theorem unpackRoot (unpack : HighUnpack) (p : Start s t raw tab) (spans : Spans t.external tab raw chunks)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ∃ u, SavedRoot s u 0x37a0 tab raw chunks ∧
      dword u 0 = presence (tab.fields 1) ∧
      ∀ f, tab.fields 1 = some f → ScanRoot s u 0x37a0 tab raw chunks f [] := by
  obtain ⟨a,pa,names,ptr,arg⟩ := storeRoot p spans safe walk
  obtain ⟨b,w,step⟩ := x379b (pa.site rootFound) pa.pushRoom
  have call := pa.invoke pa.constants w (Nat.lt_of_lt_of_le (by decide) pa.wide)
  have := p.args.localNat 480 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have := pa.spNat
  obtain ⟨u,r,ch,grid,cert⟩ := call.certUnpack unpack step pa.table (by decide) p.root arg ptr (by omega) (by omega)
  have q := pa.after r ch (by unfold ReplyLocal Spills SpanAt; intros; omega)
  have pu := pa.afterCall ⟨q,pa.safe,pa.cert.join cert⟩ r ch (by unfold TableAway Spills SpanAt; intros; omega)
    (by unfold Spills SpanAt; intros; omega)
  refine ⟨u,pu,by rw [dword,r.result]; exact low32 _,?_⟩
  intro f eq
  exact ⟨pu,grid f eq,p.table.below (by decide) p.root eq,
    names.transport ch (by unfold Spills SpanAt; intros; omega)⟩

theorem maskRoot (exit : HighEpilogue) (unpack : HighUnpack) (p : Start s t raw tab) (spans : Spans t.external tab raw chunks)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ((¬ ∃ f, tab.fields 1 = some f ∧ HasMask f) ∧ Reject s) ∨
     ∃ f u, tab.fields 1 = some f ∧ HasMask f ∧ ScanRoot s u 0x37ad tab raw chunks f [] := by
  obtain ⟨a,pa,ret,whenSome⟩ := unpackRoot unpack p spans safe walk
  obtain ⟨b,hb,gb⟩ := x37a0 (CertCursor.start (pa.site rootFound))
  obtain ⟨c,hc,gc,fc⟩ := x37a2 hb
  obtain ⟨u,hu,gu⟩ := x37a7 hc
  have val : dword b 0 = presence (tab.fields 1) - 1 := by
    rw [dword,gb,ret]; exact low32 _
  rw [fc,val,show (0x1fe : BitVec 32).toNat = 510 by rfl,maskBounds] at hu
  have kept : RootKept a u := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gu,gc,gb] <;> rfl))
  cases eq : tab.fields 1 with
  | none =>
    rw [eq] at hu
    exact .inl ⟨by rintro ⟨_,bad,_⟩; contradiction,
      rejectEarlier exit (pa.next hu kept).toChecked⟩
  | some f =>
    rw [eq,presence] at hu
    by_cases ok : 0 < f.bits.toNat ∧ f.bits.toNat ≤ 511
    · rw [decide_eq_true ok] at hu
      exact .inr ⟨f,u,rfl,ok,(whenSome f eq).next hu kept⟩
    rw [decide_eq_false ok] at hu
    exact .inl ⟨by rintro ⟨_,h,val⟩; cases h; exact ok val,
      rejectEarlier exit (pa.next hu kept).toChecked⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
