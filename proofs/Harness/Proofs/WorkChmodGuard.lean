import Harness.Proofs.WorkChmodOps
import Harness.Proofs.ProcessToolsInitial

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ProcessResults Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsElf (modeGuardCode modeGuardFound octalCode octalFound goodMode modeBounds octalArithmetic)
open Controller (word natWord)

variable {s t u : CPU} {xs : Bytes}

theorem modeCheck (p : Binary.Site modeGuardCode s 0x1e8b)
    (read : DataReadable s 0x100030210 1) :
    ∃ t, ToolsTrace.Cursor modeGuardCode s t
      (if goodMode (gpr s 0) (memLoad s.external 0x100030210 8) then 0x1f4c else 0x1eaf) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧
      (goodMode (gpr s 0) (memLoad s.external 0x100030210 8) →
        octet t 1 = memLoad s.external 0x100030210 8) := by
  obtain ⟨a,pa,ea⟩ := at1e8b p.tracked
  obtain ⟨b,pb,eb,flag⟩ := at1e8f pa
  obtain ⟨c,pc,ec⟩ := at1e93 pb
  have v : gpr a 1 = gpr s 0 + (-5#64) := by rw [ea]; rfl
  simp only [flag,v,decide_eq_true_eq,modeBounds,ite_not] at pc
  by_cases bounds : 0 < (gpr s 0).toNat ∧ (gpr s 0).toNat ≤ 4
  · rw [ite_eq_left bounds] at pc
    obtain ⟨d,pd,ed⟩ := at1e95 pc (read.of_external_eq pc.mem)
    obtain ⟨e,pe,ee,count⟩ := at1e9c pd
    obtain ⟨f,pf,ef⟩ := at1ea0 pe
    have n : gpr d 0 = gpr s 0 := by rw [ed,ec,eb,ea]; rfl
    simp only [count,n,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not] at pf
    by_cases four : gpr s 0 = 4
    · rw [ite_eq_left four] at pf
      obtain ⟨g,pg,eg,zero⟩ := at1ea6 pf
      obtain ⟨t,pt,et⟩ := at1ea9 pg
      have value : octet f 1 = memLoad s.external 0x100030210 8 := by
        rw [octet,ef,ee,ed,pc.mem]
        exact Controller.octet_wide _
      simp only [zero,value,beq_iff_eq] at pt
      have iff' : goodMode (gpr s 0) (memLoad s.external 0x100030210 8) ↔
          memLoad s.external 0x100030210 8 = 48 :=
        ⟨fun ok => ok.2.2 four,fun ok => ⟨bounds.1,bounds.2,fun _ => ok⟩⟩
      refine ⟨t,by simp only [iff']; exact pt,?_,?_,?_⟩
      · rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
      · rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
      · intro _
        rw [octet,et,eg]
        exact value
    · rw [ite_eq_right four] at pf
      rw [ite_eq_left (show goodMode (gpr s 0) (memLoad s.external 0x100030210 8)
        from ⟨bounds.1,bounds.2,fun h => (four h).elim⟩)]
      refine ⟨f,pf,?_,?_,?_⟩
      · rw [ef,ee,ed,ec,eb,ea]; rfl
      · rw [ef,ee,ed,ec,eb,ea]; rfl
      · intro _
        rw [octet,ef,ee,ed,pc.mem]
        exact Controller.octet_wide _
  · rw [ite_eq_right bounds] at pc
    rw [ite_eq_right (show ¬ goodMode (gpr s 0) (memLoad s.external 0x100030210 8)
      from fun h => bounds ⟨h.1,h.2.1⟩)]
    refine ⟨c,pc,?_,?_,fun h => (bounds ⟨h.1,h.2.1⟩).elim⟩
    · rw [ec,eb,ea]; rfl
    · rw [ec,eb,ea]; rfl

theorem stringByte {a : Word} (h : CStringAt t a xs) : DataReadable t (a+0) 1 ∧
    memLoad t.external (a+0) 8 = (xs.headD 0).toBitVec := by
  refine ⟨h.src.read 0 (by simp),?_⟩
  have v := resident8 h.src.data 0 (by simp)
  cases xs <;> exact v

theorem stringNext {a : Word} {x : UInt8} (h : CStringAt t a (x::xs))
    (eq : u.external = t.external) : CStringAt u (a+1) xs :=
  ⟨Controller.UTF8.sameBytes (h.src.cut (d := [x]) (raw := xs ++ [0])) eq,
    fun e => h.clean (List.mem_cons_of_mem _ e)⟩

theorem goodLength (xs : Bytes) (len : xs.length ≤ 65536) :
    goodMode (word xs.length) (xs.headD 0).toBitVec ↔
      ResultIO.modeLengthError xs = false := by
  have sz : (word xs.length).toNat = xs.length := natWord (by omega)
  have four : word xs.length = 4 ↔ xs.length = 4 := by
    rw [← BitVec.toNat_inj,sz,show (4 : Word).toNat = 4 from rfl]
  rw [goodMode,sz,four]
  cases xs with
  | nil => decide
  | cons x xs =>
    have digit : x.toBitVec = 48 ↔ x = 48 := by
      exact (show ∀ x : UInt8, x.toBitVec = 48 ↔ x = 48 by decide) x
    have first : (some x != some 48) = decide (x ≠ 48) :=
      (show ∀ b : UInt8, (some b != some 48) = decide (b ≠ 48) by decide) x
    rw [List.headD_cons,digit,ResultIO.modeLengthError,List.head?_cons,first]
    by_cases h : x = 48 <;> simp [h] <;> omega

theorem pushed {dest ret : Nat} (p : ToolsTrace.Pushed s t dest (pcAt ret))
    (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat + 8 ≤ 0x103ff0000) :
    ToolsShared.Room t ∧ stackTop t = pcAt ret ∧
      Changed s.external t.external (Spills s 2) ∧
      Changed s.external (libSpill t) (Spills s 2) := by
  have src : ToolsShared.Room s := ⟨by omega,high⟩
  have addr := src.push
  have dst : ToolsShared.Room t := by
    unfold ToolsShared.Room
    rw [p.sp]
    omega
  have first : Changed s.external t.external (Spills s 2) := by
    rw [p.mem]
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt Spills; intros; omega)
  refine ⟨dst,?_,first,first.trans ((spill dst).widen ?_)⟩
  · change memLoad t.external (stackPtr t) 64 = _
    rw [p.sp,p.slot]
  · have second := dst.push
    rw [p.sp] at second
    unfold SpanAt Spills
    intros
    omega

theorem modeString (data : Resident s.external 0x100030210 (xs ++ [0]))
    (clean : 0 ∉ xs) (len : xs.length ≤ 65536) (mem : Loaded s.external)
    (low : 0x103ef0408 ≤ (stackPtr s).toNat) (diff : Changed s.external t.external (Spills s 2)) :
    CStringAt t 0x100030210 xs := by
  have base : (0x100030210 : Word).toNat = 0x100030210 := rfl
  have bound : (xs ++ [0]).length ≤ 65537 := by simp; omega
  have saved := diff.bytes data (by omega) (by unfold Spills; intros; omega)
  exact ⟨(diff.live mem).bytes saved (.inl (by omega)),clean⟩

open ProcessTools (OffGate)

variable {c : Region}
abbrev Safe := ProcessTools.Path OffGate

theorem Safe.route (h : Safe s t) : ProcessResults.Route s t := by
  induction h with
  | nil => exact .nil _
  | cons _ st _ ih => exact .cons st ih

theorem above (hi : 0x1000018e1 < s.RIP.toNat) : OffGate s := by
  constructor
  · intro h
    rw [h] at hi
    exact (by decide : ¬ (0x1000018e1 < ToolIO.toolArgsReturnPC.toNat)) hi
  · intro h
    rw [h] at hi
    exact (by decide : ¬ (0x1000018e1 < ToolIO.dispatchPC.toNat)) hi

theorem late (p : ToolsTrace.LocalPath c s t)
    (bound : 0x1000018e1 < (pcAt c.base).toNat := by decide) : Safe s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons (above (Nat.lt_of_lt_of_le bound m.1)) st ih

theorem continuation {i : Nat} (atPc : s.RIP = pcAt i)
    (step : ToolsTrace.Step s t) (rest : Safe t u)
    (bound : 0x1000018e1 < (pcAt i).toNat := by decide) : Safe s u :=
  .cons (above (by rw [atPc]; exact bound)) step rest

private theorem flowSafe (h : TracedFlow strlenCode s t) : Safe s t :=
  ProcessTools.Path.early (ParserRoute.ofFlow h)

theorem length (site : Binary.Site modeGuardCode s 0x1e7f) (mem : Loaded s.external)
    (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat + 8 ≤ 0x103ff0000)
    (data : Resident s.external 0x100030210 (xs ++ [0]))
    (clean : 0 ∉ xs) (len : xs.length ≤ 65536) :
    ∃ u, Safe s u ∧ Exit s u 0x1e8b ∧ gpr u 0 = word xs.length := by
  obtain ⟨t,pt,gt⟩ := at1e7f site.tracked
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [gt]; rfl
  have room : ToolsShared.Room t := by rw [ToolsShared.Room,sp]; exact ⟨by omega,high⟩
  have load : Loaded t.external := by rw [pt.mem]; exact mem
  have space := room.push
  rw [sp] at space
  obtain ⟨a,p⟩ := call1e86 pt.toSite (load.write (.inr (by omega)))
  obtain ⟨dest,addr,first,diff⟩ := pushed p (by rw [sp]; exact low) (by rw [sp]; exact high)
  have image := first.live load
  have layout := libLayout dest image (by rw [addr]; decide) strlenFound
  have beginCall : Binary.Site strlenCode a 0xf70 :=
    ⟨p.ready,p.rip,site.wide,image.code strlenFound⟩
  unfold Spills at diff
  rw [sp,pt.mem] at diff
  obtain ⟨u,out⟩ := strlen_ret_traced (xs := xs) beginCall layout (by
    intro z eq
    rw [p.keep 7 (by decide),gt]
    exact modeString data clean len mem low (by rw [eq]; exact diff))
  have ip := out.rip.trans addr
  have flow := out.path.resume (by rw [ip]; exact p.resume)
  have run := flowSafe flow
  refine ⟨u,(late pt.route).join (continuation pt.rip p.trace run),
    ⟨out.ready,ip,by rw [out.mem]; exact diff,?_,?_⟩,out.value⟩
  · rw [out.sp,p.sp,pushAddr,BitVec.sub_add_cancel,sp]
  · rw [out.saved 5 (by decide),p.keep 5 (by decide),gt]; rfl

end JobChannel.HTTPS.Agent.WorkChmod
