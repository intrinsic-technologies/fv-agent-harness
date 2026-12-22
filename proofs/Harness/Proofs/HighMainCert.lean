import Harness.Proofs.HighMainCertArgs

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s : X86.State σ}

private theorem afterTest {u v : X86.State σ} {fail check pass : Nat}
    (path : ProtectedPath s v (if cond u 14 then fail else check)) (regs : gpr v = gpr s)
    (z : (CoreTransfer.status u).ZF = ((gpr s 0 &&& gpr s 0) == 0))
    (sign : (CoreTransfer.status u).SF = (gpr s 0 &&& gpr s 0).msb)
    (ov : (CoreTransfer.status u).OF = false)
    (checkSize : ProtectedPath s v check →
      ∃ t, ProtectedPath s t (if !decide ((gpr s 0).toInt ≤ (gpr s 2).toInt)
        then fail else pass) ∧ gpr t = gpr s) :
    ∃ t, ProtectedPath s t (Code.guarded s fail pass) ∧ gpr t = gpr s := by
  have neg : cond u 14 = decide ((gpr s 0).toInt ≤ 0) := by
    rw [CoreTransfer.cond,condHolds_14,z,sign,ov,BitVec.and_self,signed_test]
  simp only [neg,decide_eq_true_eq] at path
  unfold Code.guarded
  split
  · rename_i no
    rw [ite_eq_left no] at path
    exact ⟨v,path,regs⟩
  rename_i pos
  rw [ite_eq_right pos] at path
  exact checkSize path

private theorem afterCompare {v w t : X86.State σ} {fail pass : Nat}
    (path : ProtectedPath s t (if cond w 15 then fail else pass))
    (flags : CoreTransfer.status w = cmpSpec (gpr v 0) (gpr v 2))
    (before : gpr v = gpr s) (after : gpr t = gpr v) :
    ∃ t, ProtectedPath s t (if !decide ((gpr s 0).toInt ≤ (gpr s 2).toInt)
      then fail else pass) ∧ gpr t = gpr s := by
  have long : cond w 15 = !decide ((gpr s 0).toInt ≤ (gpr s 2).toInt) := by
    rw [CoreTransfer.cond,condHolds_15,flags,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt,before]
  rw [long] at path
  exact ⟨_,path,after.trans before⟩

private theorem readHeaderGuard [DataModel σ] (h : At s 0x4a05) :
    ∃ t, ProtectedPath s t (Code.guarded s 0x4bc1 0x4a17) ∧ gpr t = gpr s := by
  obtain ⟨u,pu,gu,f⟩ := (ProtectedPath.start h).plain (op := op4a05 h.wide) 0x4a08
    (pinned4a05 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv⟩ := pu.branch (op := op4a08 h.wide) 0x4bc1 0x4a0e 14
    (pinned4a08 h.wide) pu.ip rfl rfl
  refine afterTest (u := u) pv (gv.trans gu) f.flags.2.2.2.1 f.flags.2.2.2.2.1 f.flags.2.2.2.2.2 ?_
  intro size
  obtain ⟨w,pw,gw,f⟩ := size.plain (op := op4a0e h.wide) 0x4a11
    (pinned4a0e h.wide) size.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pw.branch (op := op4a11 h.wide) 0x4bc1 0x4a17 15
    (pinned4a11 h.wide) pw.ip rfl rfl
  exact afterCompare (v := v) (w := w) pt (sameFlags f.flags) (gv.trans gu) (gt.trans gw)

private theorem readHeaderCount [DataModel σ] (h : At s 0x4a17) :
    ∃ t, ProtectedPath s t (if (dword s 8 + dword s 0).toNat ≤ 4 then 0x49ec else 0x4a20) ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 + dword s 0).setWidth 64) := by
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start h).edit (op := op4a17 h.wide) 0x4a1a 8
    ((dword s 8 + dword s 0).setWidth 64) (pinned4a17 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv,f⟩ := pu.plain (op := op4a1a h.wide) 0x4a1e
    (pinned4a1a h.wide) pu.ip rfl rfl
  have count : dword u 8 = dword s 8 + dword s 0 := by
    simp [dword,gu,setReg]
  have more : cond v 6 = decide ((dword s 8 + dword s 0).toNat ≤ ((4 : BitVec 32)).toNat) := by
    have flags : CoreTransfer.status v = cmpSpec (dword u 8) ((4 : BitVec 32)) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_6,flags,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,count]
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op4a1e h.wide) 0x49ec 0x4a20 6
    (pinned4a1e h.wide) pv.ip rfl rfl
  simp only [more,decide_eq_true_eq] at pt
  exact ⟨_,pt,gt.trans (gv.trans gu)⟩

private theorem readQueryGuard [DataModel σ] (h : At s 0x4a6e) :
    ∃ t, ProtectedPath s t (Code.guarded s 0x4bd3 0x4a80) ∧ gpr t = gpr s := by
  obtain ⟨u,pu,gu,f⟩ := (ProtectedPath.start h).plain (op := op4a6e h.wide) 0x4a71
    (pinned4a6e h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv⟩ := pu.branch (op := op4a71 h.wide) 0x4bd3 0x4a77 14
    (pinned4a71 h.wide) pu.ip rfl rfl
  refine afterTest (u := u) pv (gv.trans gu) f.flags.2.2.2.1 f.flags.2.2.2.2.1 f.flags.2.2.2.2.2 ?_
  intro size
  obtain ⟨w,pw,gw,f⟩ := size.plain (op := op4a77 h.wide) 0x4a7a
    (pinned4a77 h.wide) size.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pw.branch (op := op4a7a h.wide) 0x4bd3 0x4a80 15
    (pinned4a7a h.wide) pw.ip rfl rfl
  exact afterCompare (v := v) (w := w) pt (sameFlags f.flags) (gv.trans gu) (gt.trans gw)

private theorem readQueryCount [DataModel σ] (h : At s 0x4a80) :
    ∃ t, ProtectedPath s t (if (dword s 8 + dword s 0).toNat < (dword s 12).toNat then 0x4a4f else 0x4a88) ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 + dword s 0).setWidth 64) := by
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start h).edit (op := op4a80 h.wide) 0x4a83 8
    ((dword s 8 + dword s 0).setWidth 64) (pinned4a80 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv,f⟩ := pu.plain (op := op4a83 h.wide) 0x4a86
    (pinned4a83 h.wide) pu.ip rfl rfl
  have count : dword u 8 = dword s 8 + dword s 0 := by
    simp [dword,gu,setReg]
  have more : cond v 2 = decide ((dword s 8 + dword s 0).toNat < (dword s 12).toNat) := by
    have flags : CoreTransfer.status v = cmpSpec (dword u 8) (dword u 12) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,count]
    rw [show dword u 12 = dword s 12 by rw [dword,gu]; rfl]
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op4a86 h.wide) 0x4a4f 0x4a88 2
    (pinned4a86 h.wide) pv.ip rfl rfl
  simp only [more,decide_eq_true_eq] at pt
  exact ⟨_,pt,gt.trans (gv.trans gu)⟩

private theorem writeHeaderGuard [DataModel σ] (h : At s 0x4b56) :
    ∃ t, ProtectedPath s t (Code.guarded s 0x4bd3 0x4b60) ∧ gpr t = gpr s := by
  obtain ⟨u,pu,gu,f⟩ := (ProtectedPath.start h).plain (op := op4b56 h.wide) 0x4b59
    (pinned4b56 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv⟩ := pu.branch (op := op4b59 h.wide) 0x4bd3 0x4b5b 14
    (pinned4b59 h.wide) pu.ip rfl rfl
  refine afterTest (u := u) pv (gv.trans gu) f.flags.2.2.2.1 f.flags.2.2.2.2.1 f.flags.2.2.2.2.2 ?_
  intro size
  obtain ⟨w,pw,gw,f⟩ := size.plain (op := op4b5b h.wide) 0x4b5e
    (pinned4b5b h.wide) size.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pw.branch (op := op4b5e h.wide) 0x4bd3 0x4b60 15
    (pinned4b5e h.wide) pw.ip rfl rfl
  exact afterCompare (v := v) (w := w) pt (sameFlags f.flags) (gv.trans gu) (gt.trans gw)

private theorem writeHeaderCount [DataModel σ] (h : At s 0x4b60) :
    ∃ t, ProtectedPath s t (if (dword s 10 + dword s 0).toNat < 5 then 0x4b37 else 0x4b69) ∧
      gpr t = setReg (gpr s) 10 ((dword s 10 + dword s 0).setWidth 64) := by
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start h).edit (op := op4b60 h.wide) 0x4b63 10
    ((dword s 10 + dword s 0).setWidth 64) (pinned4b60 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv,f⟩ := pu.plain (op := op4b63 h.wide) 0x4b67
    (pinned4b63 h.wide) pu.ip rfl rfl
  have count : dword u 10 = dword s 10 + dword s 0 := by
    simp [dword,gu,setReg]
  have more : cond v 2 = decide ((dword s 10 + dword s 0).toNat < ((5 : BitVec 32)).toNat) := by
    have flags : CoreTransfer.status v = cmpSpec (dword u 10) ((5 : BitVec 32)) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,count]
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op4b67 h.wide) 0x4b37 0x4b69 2
    (pinned4b67 h.wide) pv.ip rfl rfl
  simp only [more,decide_eq_true_eq] at pt
  exact ⟨_,pt,gt.trans (gv.trans gu)⟩

private theorem writeBatchGuard [DataModel σ] (h : At s 0x4b8b) :
    ∃ t, ProtectedPath s t (Code.guarded s 0x4bd3 0x4b95) ∧ gpr t = gpr s := by
  obtain ⟨u,pu,gu,f⟩ := (ProtectedPath.start h).plain (op := op4b8b h.wide) 0x4b8e
    (pinned4b8b h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv⟩ := pu.branch (op := op4b8e h.wide) 0x4bd3 0x4b90 14
    (pinned4b8e h.wide) pu.ip rfl rfl
  refine afterTest (u := u) pv (gv.trans gu) f.flags.2.2.2.1 f.flags.2.2.2.2.1 f.flags.2.2.2.2.2 ?_
  intro size
  obtain ⟨w,pw,gw,f⟩ := size.plain (op := op4b90 h.wide) 0x4b93
    (pinned4b90 h.wide) size.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pw.branch (op := op4b93 h.wide) 0x4bd3 0x4b95 15
    (pinned4b93 h.wide) pw.ip rfl rfl
  exact afterCompare (v := v) (w := w) pt (sameFlags f.flags) (gv.trans gu) (gt.trans gw)

private theorem writeBatchCount [DataModel σ] (h : At s 0x4b95) :
    ∃ t, ProtectedPath s t (if (dword s 10 + dword s 0).toNat < (dword s 9).toNat then 0x4b6c else 0x4b9d) ∧
      gpr t = setReg (gpr s) 10 ((dword s 10 + dword s 0).setWidth 64) := by
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start h).edit (op := op4b95 h.wide) 0x4b98 10
    ((dword s 10 + dword s 0).setWidth 64) (pinned4b95 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv,f⟩ := pu.plain (op := op4b98 h.wide) 0x4b9b
    (pinned4b98 h.wide) pu.ip rfl rfl
  have count : dword u 10 = dword s 10 + dword s 0 := by
    simp [dword,gu,setReg]
  have more : cond v 2 = decide ((dword s 10 + dword s 0).toNat < (dword s 9).toNat) := by
    have flags : CoreTransfer.status v = cmpSpec (dword u 10) (dword u 9) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,count]
    rw [show dword u 9 = dword s 9 by rw [dword,gu]; rfl]
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op4b9b h.wide) 0x4b6c 0x4b9d 2
    (pinned4b9b h.wide) pv.ip rfl rfl
  simp only [more,decide_eq_true_eq] at pt
  exact ⟨_,pt,gt.trans (gv.trans gu)⟩

private theorem writeFailureGuard [DataModel σ] (h : At s 0x4c55) :
    ∃ t, ProtectedPath s t (Code.guarded s 0x4c68 0x4c5f) ∧ gpr t = gpr s := by
  obtain ⟨u,pu,gu,f⟩ := (ProtectedPath.start h).plain (op := op4c55 h.wide) 0x4c58
    (pinned4c55 h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv⟩ := pu.branch (op := op4c58 h.wide) 0x4c68 0x4c5a 14
    (pinned4c58 h.wide) pu.ip rfl rfl
  refine afterTest (u := u) pv (gv.trans gu) f.flags.2.2.2.1 f.flags.2.2.2.2.1 f.flags.2.2.2.2.2 ?_
  intro size
  obtain ⟨w,pw,gw,f⟩ := size.plain (op := op4c5a h.wide) 0x4c5d
    (pinned4c5a h.wide) size.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pw.branch (op := op4c5d h.wide) 0x4c68 0x4c5f 15
    (pinned4c5d h.wide) pw.ip rfl rfl
  exact afterCompare (v := v) (w := w) pt (sameFlags f.flags) (gv.trans gu) (gt.trans gw)

private theorem writeFailureCount [DataModel σ] (h : At s 0x4c5f) :
    ∃ t, ProtectedPath s t (if (dword s 8 + dword s 0).toNat < 5 then 0x4c3b else 0x4c68) ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 + dword s 0).setWidth 64) := by
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start h).edit (op := op4c5f h.wide) 0x4c62 8
    ((dword s 8 + dword s 0).setWidth 64) (pinned4c5f h.wide) h.ip rfl rfl
  obtain ⟨v,pv,gv,f⟩ := pu.plain (op := op4c62 h.wide) 0x4c66
    (pinned4c62 h.wide) pu.ip rfl rfl
  have count : dword u 8 = dword s 8 + dword s 0 := by
    simp [dword,gu,setReg]
  have more : cond v 2 = decide ((dword s 8 + dword s 0).toNat < ((5 : BitVec 32)).toNat) := by
    have flags : CoreTransfer.status v = cmpSpec (dword u 8) ((5 : BitVec 32)) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,count]
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op4c66 h.wide) 0x4c3b 0x4c68 2
    (pinned4c66 h.wide) pv.ip rfl rfl
  simp only [more,decide_eq_true_eq] at pt
  exact ⟨_,pt,gt.trans (gv.trans gu)⟩

end

theorem protectedEnter : ProtectedEnter := by
  intro s p h
  cases p <;> try exact ⟨_,ProtectedPath.start h,rfl⟩
  exact (ProtectedPath.start h).edit (op := op4a68 h.wide) 0x4a6e 13 1 (pinned4a68 h.wide) h.ip rfl rfl

theorem protectedGuard : ProtectedGuard := by
  intro p s h
  cases p
  · exact readHeaderGuard h
  · exact readQueryGuard h
  · exact writeHeaderGuard h
  · exact writeBatchGuard h
  · exact writeFailureGuard h

theorem protectedCount : ProtectedCount := by
  intro p s h
  cases p
  · obtain ⟨t,path,g⟩ := readHeaderCount h
    have eq (n : Nat) : n ≤ 4 ↔ n < 5 := by omega
    simp only [eq] at path
    exact ⟨_,path,g⟩
  · exact readQueryCount h
  · exact writeHeaderCount h
  · exact writeBatchCount h
  · exact writeFailureCount h

theorem enter : Enter := by
  intro s p h
  obtain ⟨t,path,regs⟩ := protectedEnter p h
  exact ⟨t,path.toCertPath,regs⟩

theorem guard : Guard := by
  intro p s h
  obtain ⟨t,path,regs⟩ := protectedGuard (p := p) h
  exact ⟨t,path.toCertPath,regs⟩

theorem count : Count := by
  intro p s h
  obtain ⟨t,path,regs⟩ := protectedCount (p := p) h
  exact ⟨t,path.toCertPath,regs⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
