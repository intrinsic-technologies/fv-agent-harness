import Harness.Proofs.ProcessToolsPrefixOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer.Compare
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller.UTF8
open JobChannel.Controller (octet_wide word word32)
open ToolsShared ToolsArgs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : CPU} {k i : Nat} {x : UInt8} {xs : Bytes}

private def Stable (s t : CPU) : Prop :=
  ∀ r : Reg, r ≠ 0 → r ≠ 8 → r ≠ 9 → r ≠ 10 → gpr t r = gpr s r

private theorem sameByte (h : Binary.Site strncmpCode s 0xfe3)
    (equal : octet s 9 = octet s 10) (nz : dword s 9 ≠ 0) :
    ∃ t, ToolsTrace.Cursor strncmpCode s t 0xffa ∧ Stable s t := by
  obtain ⟨a,pa,ga,za⟩ := atfe3 h.tracked
  have cmp : cond a 4 = true := by rw [za,equal,beq_self_eq_true]
  obtain ⟨b,pb,gb⟩ := atfe6 pa
  have set : octet b 10 = 1 := by
    rw [octet,gb,cmp]
    change (mergeGPR 8 (1#8) (gpr a 10)).setWidth 8 = _
    rw [Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]
    rfl
  obtain ⟨c,pc,gc,zc⟩ := atfea pb
  have same : dword b 9 = dword s 9 := by rw [dword,gb,ga]; rfl
  have test : cond c 5 = true := by
    rw [zc,same,beq_eq_false_iff_ne.mpr nz]
    rfl
  obtain ⟨d,pd,gd⟩ := atfed pc
  have set' : octet d 9 = 1 := by
    rw [octet,gd,test]
    change (mergeGPR 8 (1#8) (gpr c 9)).setWidth 8 = _
    rw [Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]
    rfl
  have other : octet d 10 = 1 := by
    rw [octet,gd,gc]
    exact set
  obtain ⟨e,pe,ge,ze⟩ := atff1 pd
  have pass : cond e 4 = false := by rw [ze,set',other]; rfl
  obtain ⟨f,pf,gf,zf⟩ := atff4 pe
  obtain ⟨g,pg,gg⟩ := atff8 pf
  rw [zf,pass] at pg
  refine ⟨g,pg,?_⟩
  intro r n0 _ n9 n10
  rw [gg,gf,ge,gd,gc,gb,ga]
  simp only [setReg,ite_eq_right n0,ite_eq_right n9,ite_eq_right n10]

private theorem compare (h : Binary.Site strncmpCode s 0xfd0)
    (left : ByteSource s (bump (gpr s 7) k) (x::xs))
    (right : ByteSource s (bump (gpr s 6) k) (x::xs))
    (idx : gpr s 1 = word k) (nz : x ≠ 0) :
    ∃ t, ToolsTrace.Cursor strncmpCode s t 0xffa ∧ Stable s t := by
  obtain ⟨a,pa,ga⟩ := atfd0 h.tracked
  have ptr : gpr a 7 + (gpr a 1 <<< 0) + 0 = bump (gpr s 7) k + 0 := by
    rw [BitVec.shiftLeft_zero,ga]
    change gpr s 7 + gpr s 1 + 0 = _
    rw [idx]; rfl
  have l := readFirst (sameBytes left pa.mem)
  obtain ⟨b,pb,gb⟩ := atfd3 pa (by rw [ptr]; exact l.1)
  have ptr' : gpr b 6 + (gpr b 1 <<< 0) + 0 = bump (gpr s 6) k + 0 := by
    rw [BitVec.shiftLeft_zero,gb,ga]
    change gpr s 6 + gpr s 1 + 0 = _
    rw [idx]; rfl
  have r := readFirst (sameBytes right pb.mem)
  obtain ⟨c,pc,gc⟩ := atfd8 pb (by rw [ptr']; exact r.1)
  obtain ⟨d,pd,gd⟩ := atfdd pc
  obtain ⟨e,pe,ge⟩ := atfe0 pd
  have lhs : gpr e 9 = x.toBitVec.setWidth 64 := by rw [ge,gd,gc,gb,ptr,l.2]; rfl
  have rhs : gpr e 10 = x.toBitVec.setWidth 64 := by rw [ge,gd,gc,ptr',r.2]; rfl
  have eq : octet e 9 = octet e 10 := by rw [octet,octet,lhs,rhs]
  have ne : dword e 9 ≠ 0 := by
    rw [dword,lhs,byte32]
    intro zero
    have val := congrArg BitVec.toNat zero
    rw [JobChannel.Controller.natWord32 (by have := x.toNat_lt; omega)] at val
    exact nz (UInt8.toNat_inj.mp val)
  obtain ⟨f,pf,keep⟩ := sameByte pe.toSite eq ne
  refine ⟨f,pe.join pf,?_⟩
  intro q n0 n8 n9 n10
  rw [keep q n0 n8 n9 n10,ge,gd,gc,gb,ga]
  simp only [setReg,ite_eq_right n0,ite_eq_right n8,ite_eq_right n9,ite_eq_right n10]

private theorem count {i j : Nat} (low : i ≤ j) (small : j < 2^64) :
    (word j == word i) = decide (j = i) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have q := congrArg BitVec.toNat h
    rw [JobChannel.Controller.natWord small,JobChannel.Controller.natWord (by omega)] at q
    exact q
  · intro h; rw [h]

private def Fixed (s t : CPU) : Prop :=
  ∀ r : Reg, r ≠ 0 → r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → gpr t r = gpr s r

private theorem loop (h : Binary.Site strncmpCode s (if xs = [] then 0x1002 else 0xfd0))
    (left : ByteSource s (bump (gpr s 7) k) xs) (right : ByteSource s (bump (gpr s 6) k) xs)
    (idx : gpr s 1 = word k) (len : gpr s 2 = word (k + xs.length))
    (small : k + xs.length < 2^64) (clean : 0 ∉ xs) :
    ∃ t, ToolsTrace.Cursor strncmpCode s t 0x1004 ∧ Fixed s t ∧ gpr t 0 = 0 := by
  induction xs generalizing s k with
  | nil =>
    obtain ⟨t,p,g⟩ := at1002 h.tracked
    refine ⟨t,p,?_,by rw [g,BitVec.xor_self]; rfl⟩
    intro r n _ _ _ _
    rw [g,setReg,ite_eq_right n]
  | cons x xs ih =>
    rw [List.length_cons] at small len
    rw [ite_eq_right (by simp)] at h
    obtain ⟨a,pa,keep⟩ := compare h left right idx (by intro eq; apply clean; simp [eq])
    obtain ⟨b,pb,gb⟩ := atffa pa
    obtain ⟨c,pc,gc,test⟩ := atffd pb
    obtain ⟨d,pd,gd⟩ := at1000 pc
    have next : gpr b 1 = word (k+1) := by
      rw [gb,keep 1 (by decide) (by decide) (by decide) (by decide),idx]
      unfold word
      rw [BitVec.ofNat_add]
      rfl
    have size : gpr b 2 = word (k+1+xs.length) := by
      rw [gb]
      change gpr a 2 = _
      rw [keep 2 (by decide) (by decide) (by decide) (by decide),len]
      congr 1
      omega
    have branch : (if cond c 5 then 0xfd0 else 0x1002 : Nat) =
        if xs = [] then 0x1002 else 0xfd0 := by
      rw [test,size,next,count (by omega) (by omega)]
      cases xs <;> simp
    rw [branch] at pd
    have stays : Fixed s d := by
      intro r n0 n1 n8 n9 n10
      rw [gd,gc,gb,setReg,ite_eq_right n1]
      exact keep r n0 n8 n9 n10
    have lhs : ByteSource d (bump (gpr d 7) (k+1)) xs := by
      rw [stays 7 (by decide) (by decide) (by decide) (by decide) (by decide),bump_add]
      exact sameBytes (left.cut (d := [x]) (raw := xs)) pd.mem
    have rhs : ByteSource d (bump (gpr d 6) (k+1)) xs := by
      rw [stays 6 (by decide) (by decide) (by decide) (by decide) (by decide),bump_add]
      exact sameBytes (right.cut (d := [x]) (raw := xs)) pd.mem
    obtain ⟨t,pt,done,v⟩ := ih pd.toSite lhs rhs (by rw [gd,gc,next])
      (by rw [gd,gc,size]) (by omega) (fun bad => clean (List.mem_cons_of_mem _ bad))
    exact ⟨t,pd.join pt,fun r a b c d e => (done r a b c d e).trans (stays r a b c d e),v⟩

theorem equal_ret (h : Binary.Site strncmpCode s 0xfc0) (l : LibLayout strncmpCode s)
    (src : ∀ t : CPU, t.external = libSpill s →
      ByteSource t (gpr s 7) xs ∧ ByteSource t (gpr s 6) xs)
    (len : gpr s 2 = word xs.length) (small : xs.length < 2^64)
    (nonempty : xs ≠ []) (clean : 0 ∉ xs) :
    ∃ u, TracedReturned strncmpCode s u (libSpill s) 0 := by
  obtain ⟨a,ha,keep⟩ := libEnter h l 0xfc1 0xfc4 (fun p => atfc1 p) rfl rfl rfl
  obtain ⟨b,pb,gb,fb⟩ := atfc4 ha.toSite.tracked
  obtain ⟨d,pd,gd⟩ := atfc7 pb
  rw [fb,keep 2 (by decide) (by decide),len,word,
    countNonzero (List.length_pos_iff.mpr nonempty) small] at pd
  obtain ⟨e,pe,ge⟩ := atfc9 pd
  obtain ⟨f,pf,gf⟩ := atfcb pe
  have hf := ha.move pf (by
    intro r hr
    have ne : r ≠ 1 := (by decide : ∀ r ∈ libFixed, r ≠ 1) _ hr
    rw [gf,ge,gd,gb,setReg,ite_eq_right ne])
  obtain ⟨left,right⟩ := src f hf.mem
  have atLoop : Binary.Site strncmpCode f (if xs = [] then 0x1002 else 0xfd0) := by
    rw [ite_eq_right nonempty]; exact hf.toSite
  obtain ⟨t,pt,rest,zero⟩ := loop (k := 0) (xs := xs) atLoop
    (by rw [bump_zero,gf,ge,gd,gb]; rw [← keep 7 (by decide) (by decide)] at left; exact left)
    (by rw [bump_zero,gf,ge,gd,gb]; rw [← keep 6 (by decide) (by decide)] at right; exact right)
    (by rw [gf,ge,BitVec.xor_self]; rfl)
    (by rw [gf,ge,gd,gb,Nat.zero_add]; exact (keep 2 (by decide) (by decide)).trans len)
    (by omega) clean
  have ht := hf.move pt (by
    intro r hr
    simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with a|a|a|a|a|a <;> subst r <;> apply rest <;> decide)
  obtain ⟨u,result⟩ := libLeave ht l.toLibMemory 0x1005 rfl rfl rfl rfl rfl
  rw [zero] at result
  exact ⟨u,result⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer.Compare
