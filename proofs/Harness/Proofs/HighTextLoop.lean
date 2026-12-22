import Harness.Proofs.HighTextCheck

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)
open History.Machine (PrivateCursor privateExec)
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

variable [DataModel σ]

omit [DataModel σ] in
theorem chain {c : Region} (a : PrivateCursor c o s i) (b : PrivateCursor c s t j) :
    PrivateCursor c o t j :=
  ⟨⟨a.toCursor.join b.toCursor,a.cert.join b.cert⟩,a.secure.join b.secure⟩

theorem trail (h : Binary.Site code s 0x29f1) (src : ByteSource s (gpr s 7) ((y :: bs) ++ rest))
    (counter : dword s 2 = word32 (bs.length+1)) (small : bs.length < 2^32) :
    ∃ t, PrivateCursor code s t (if (y :: bs).all cont then 0x2a05 else 0x2a12) ∧
      Stable s t ∧ dword t 6 = dword s 6 ∧
      ((y :: bs).all cont = true → ByteSource t (gpr t 7) rest) := by
  induction bs generalizing s y with
  | _ =>
    have r : ByteSource s (gpr s 7) (y :: (_ ++ rest)) := src
    obtain ⟨a,pa,ga⟩ := step29f1 (PrivateCursor.start h) (readAt r)
    obtain ⟨b,pb,gb⟩ := step29f4 pa
    obtain ⟨c,pc,gc,fc⟩ := step29f8 pb
    obtain ⟨d,pd,gd⟩ := step29fc pc
    have first : octet a 8 = y.toBitVec := by
      rw [octet,ga,firstByte r]
      exact narrow _ _
    have cmp : octet b 8 = y.toBitVec &&& 0xc0 := by
      rw [octet,gb,first]
      exact narrow _ _
    rw [fc,cmp,cont_test] at pd
    have fixed := ((((Stable.refl s).write ga).write gb).same gc).same gd
    rw [List.all_cons]
    cases z : cont y
    · rw [z] at pd
      exact ⟨d,pd,fixed,by rw [dword,gd,gc,gb,ga]; rfl,by simp⟩
    rw [z] at pd
    obtain ⟨e,pe,ge⟩ := step29fe pd
    obtain ⟨f,pf,gf,ff⟩ := step2a01 pe
    obtain ⟨g,pg,gg⟩ := step2a03 pf
    have width : dword e 2 = dword s 2 := by rw [dword,ge,gd,gc,gb,ga]; rfl
    have len : dword g 6 = dword s 6 := by rw [dword,gg,gf,ge,gd,gc,gb,ga]; rfl
    have move : gpr g 7 = gpr s 7 + 1 := by
      rw [gg,gf,ge,gd,gc,gb,ga]; rfl
    have next := Controller.UTF8.advance r pg.mem move
    have stable := ((fixed.write ge).write gf).same gg
    rw [ff,width,counter,decrease] at pg
    simp only [Bool.true_and]
    first
    | exact ⟨g,pg,stable,len,fun _ => next⟩
    | rename_i z' zs ih
      have nz := nonzero (Nat.succ_pos zs.length) small
      rw [List.length_cons,nz] at pg
      have dec : dword g 2 = word32 (zs.length+1) := by
        rw [dword,gg,gf,width,counter,decrease]
        change ((word32 (zs.length+1)).setWidth 64).setWidth 32 = _
        have size : zs.length + 1 < 2^32 := small
        rw [widen32 size,shrink32 size]
      obtain ⟨t,pt,st,eq,after⟩ := ih pg.toSite next dec (Nat.lt_of_succ_lt small)
      exact ⟨t,chain pg pt,stable.then st,eq.trans len,after⟩

variable [StackModel σ]

theorem scalar (h : Binary.Site code s 0x29a6) (r : Scan s bs)
    (lead : gpr s 8 = x.toBitVec.setWidth 64) (width : gpr s 2 = word (widthAfter x)) :
    ∃ t, PrivateCursor code s t (if trails x (bs.take (widthAfter x)) then 0x2a05 else 0x2a12) ∧
      Stable s t ∧ (trails x (bs.take (widthAfter x)) = true → Scan t (bs.drop (widthAfter x))) := by
  obtain ⟨a,pa,ga,fa⟩ := step29a6 (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := step29a8 pa
  have w := widthSize x
  have num : dword s 2 = word32 (widthAfter x) := by rw [dword,width,shrink32 w.2]
  rw [fa,num,r.len,natWord32 r.size,natWord32 w.2] at pb
  have fixed := ((Stable.refl s).write ga).same gb
  by_cases short : bs.length < widthAfter x
  · rw [decide_eq_true short] at pb
    have len : (bs.take (widthAfter x)).length < widthAfter x := by rw [List.length_take]; omega
    have bad : trails x (bs.take (widthAfter x)) = false := by
      cases eq : bs.take (widthAfter x) with
      | nil => rfl
      | cons y ys =>
        rw [eq] at len
        rw [trails,decide_eq_false (Nat.ne_of_lt len)]
        rfl
    rw [bad]
    exact ⟨b,pb,fixed,by simp⟩
  rw [decide_eq_false short] at pb
  have len : (bs.take (widthAfter x)).length = widthAfter x := by rw [List.length_take]; omega
  have eq := List.take_append_drop (widthAfter x) bs
  cases e : bs.take (widthAfter x) with
  | nil => rw [e,List.length_nil] at len; omega
  | cons y ys =>
    rw [e] at len eq
    have src : ByteSource b (gpr b 7) ((y :: ys) ++ bs.drop (widthAfter x)) := by
      rw [eq,gb,ga]; exact sameBytes r.src pb.mem
    have first : dword b 8 = word32 x.toNat := by
      rw [dword,gb,ga]; change (gpr s 8).setWidth 32 = _
      rw [lead,byte32]
    obtain ⟨c,pc,gc⟩ := ranges pb.toSite first src
    have next := fixed.same gc
    rw [trails,decide_eq_true len,Bool.true_and]
    cases sp : special x y
    · rw [sp] at pc
      exact ⟨c,chain pb pc,next,by simp⟩
    rw [sp] at pc
    rw [Bool.true_and]
    have counter : dword c 2 = word32 (ys.length+1) := by
      rw [dword,gc,gb,ga]
      change dword s 2 = _
      rw [num,← len]; rfl
    have small := r.size
    have bound : ys.length < 2^32 := by rw [List.length_cons] at len; omega
    obtain ⟨t,pt,f,left,after⟩ := trail pc.toSite
      (show ByteSource c (gpr c 7) ((y :: ys) ++ bs.drop (widthAfter x)) from
        by rw [gc]; exact sameBytes src pc.mem) counter bound
    refine ⟨t,chain pb (chain pc pt),next.then f,fun ok => ⟨?_,?_,after ok⟩⟩
    · rw [left,dword,gc,gb,ga,r.len,num,lower (by omega) w.2,List.length_drop]
      change ((word32 (bs.length - widthAfter x)).setWidth 64).setWidth 32 = _
      rw [widen32 (by omega),shrink32 (by omega)]
    · rw [List.length_drop]; omega

def ScanResult (s : X86.State σ) (v : Bool) : Prop :=
  ∃ t, PrivateCursor code s t (if v then 0x2a0d else 0x2a12) ∧ Stable s t

omit [DataModel σ] [StackModel σ] in
theorem ScanResult.before {v : Bool} (r : ScanResult t v) (p : PrivateCursor code s t i) (fixed : Stable s t) :
    ScanResult s v := by
  obtain ⟨u,pu,su⟩ := r
  exact ⟨u,chain p pu,fixed.then su⟩

omit [StackModel σ] in
private theorem resumeLoop (h : Binary.Site code s 0x2a05) (r : Scan s bs)
    (one : gpr s 1 = 1)
    (step : ∀ {t : X86.State σ}, Binary.Site code t 0x2973 → Scan t bs →
      bs ≠ [] → gpr t 1 = 1 → ScanResult t (text bs)) :
    ScanResult s (text bs) := by
  obtain ⟨a,pa,ga,fa⟩ := step2a05 (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := step2a07 pa
  rw [fa,r.len] at pb
  have st := ((Stable.refl s).same ga).same gb
  by_cases pos : bs = []
  · subst bs
    rw [Units.nil.text]
    exact ⟨b,pb,st⟩
  rw [nonzero (List.length_pos_iff.mpr pos) r.size] at pb
  exact (step pb.toSite (r.same pb.mem (gb.trans ga)) pos
    (by rw [gb,ga,one])).before pb st

theorem loop (h : Binary.Site code s 0x2973) (r : Scan s bs)
    (nonempty : bs ≠ []) (one : gpr s 1 = 1) : ScanResult s (text bs) := by
  suffices ∀ n : Nat, ∀ {s : X86.State σ} {bs : Bytes}, bs.length ≤ n →
      Binary.Site code s 0x2973 → Scan s bs → bs ≠ [] → gpr s 1 = 1 → ScanResult s (text bs)
    from this bs.length (Nat.le_refl _) h r nonempty one
  intro n
  induction n with
  | zero =>
    intro _ _ len _ _ ne
    exact False.elim (ne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)))
  | succ n ih =>
    intro s bs size h r ne one
    cases bs with
    | nil => contradiction
    | cons x xs =>
      rw [List.length_cons] at size
      rw [head_eq]
      obtain ⟨a,pa,sa,ra,la⟩ := fetch h r
      by_cases z : x = 0
      · rw [ite_eq_left z] at pa ⊢
        exact ⟨a,pa,sa⟩
      rw [ite_eq_right z] at pa ⊢
      obtain ⟨b,pb,sb,rb,lb⟩ := advance pa.toSite ra la
      have ab := sa.then sb
      have acc := (ab 1 (by decide)).trans one
      by_cases ascii : x.toNat < 128
      · rw [ite_eq_left ascii] at pb ⊢
        exact (resumeLoop pb.toSite rb acc (fun site src => ih (by omega) site src)).before
          (chain pa pb) ab
      rw [ite_eq_right ascii] at pb ⊢
      obtain ⟨c,pc,sc,rc,lc⟩ := gate pb.toSite rb lb
      have abc := ab.then sc
      have front := chain pa (chain pb pc)
      by_cases valid : 194 ≤ x.toNat ∧ x.toNat ≤ 244
      · rw [ite_eq_left valid] at pc ⊢
        obtain ⟨d,pd,sd,rd,ld,width⟩ := count pc.toSite rc lc ((sc 1 (by decide)).trans acc)
        obtain ⟨e,pe,se,after⟩ := scalar pd.toSite rd ld width
        have fixed := abc.then (sd.then se)
        cases ok : trails x (xs.take (widthAfter x)) <;> rw [ok] at pe
        · exact ⟨e,chain front (chain pd pe),fixed⟩
        rw [Bool.true_and]
        have le : (xs.drop (widthAfter x)).length ≤ n := by rw [List.length_drop]; omega
        exact (resumeLoop pe.toSite (after ok) ((fixed 1 (by decide)).trans one)
          (fun site src => ih le site src)).before (chain front (chain pd pe)) fixed
      · rw [ite_eq_right valid] at front ⊢
        exact ⟨c,front,abc⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
