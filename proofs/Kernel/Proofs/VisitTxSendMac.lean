import Kernel.Proofs.EgressRunGuard
import Kernel.Proofs.EgressRunMacBody
import Kernel.Proofs.EgressRunMacCmp
import Kernel.Proofs.EgressRunMacSites
import Kernel.Proofs.HighCopyIngressNetRxRouteLoop

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Direct.SlotModel.EgressRun.Filter
open Direct.IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {s : Side} {x y : View} {f : ByteArray} {i n : Nat} {pc pc' pass : Addr}
  {r : BitVec 5} {am : AddrMode} {pre : List UInt8} {Q : View → Prop}

theorem enter (ip : x.pc = 0x20951e) (safe : Inside StackOnly.Workspace (x.sp-8) 8) :
    StackOnly.RxRoute.Cert 1 x (fun y => y = EgressRun.Filter.entry x) :=
  StackOnly.RxRoute.Cert.call (.fixed EgressRun.ip20951e rfl rfl rfl) 0x206520 0x209523 (by decide +kernel) rfl (by decide) ip safe (.done rfl)

theorem lea_effect (x : View) (q : Sample) :
    (((Form.lea 0x48 0 (.base 2 (.d32 0xfffffa15))).eval x q).apply x) =
      ⟨x.pc+7,x.put 0 (x.regs[2] - 1515),x.flags,x.ram⟩ := by
  simp only [Form.lea,Form.assign,Effect.apply,Write.ram,View.ea,Disp.value,
    BitVec.setWidth_eq,BitVec.sub_eq_add_neg]
  rw [show (0xfffffa15 : BitVec 32).signExtend 64 = (-1515 : Addr) by decide +kernel]
  rfl

theorem cmp_effect (x : View) (q : Sample) :
    ((Direct.IngressFilter.cmpRax 0x48 0xfffffa4b).eval x q).apply x =
      ⟨x.pc+6,x.regs,(cmpSpec x.regs[0] 0xfffffffffffffa4b).store x.flags,x.ram⟩ := by
  simp only [Direct.IngressFilter.cmpRax,Form.flagOp,Effect.apply,Write.ram]
  rw [show (0xfffffa4b : BitVec 32).signExtend 64 = (0xfffffffffffffa4b : Addr) by decide +kernel]
  rfl

theorem branch (x : View) :
    StackOnly.RxRoute.Cert 1 ⟨0x20652d,x.put 0 (x.regs[2] - 1515),
      (cmpSpec (x.regs[2] - 1515) 0xfffffffffffffa4b).store x.flags,x.ram⟩ (Guarded x) := by
  refine StackOnly.RxRoute.Cert.jcc32 (.fixed ip20652d rfl rfl rfl) 0x2066e8 0x206533 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,guard_pc]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free]

theorem compareSize (x : View) :
    StackOnly.RxRoute.Cert 2 ⟨0x206527,x.put 0 (x.regs[2] - 1515),x.flags,x.ram⟩ (Guarded x) := by
  refine .step (.fixed ip206527 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  rw [cmp_effect]
  have ax : (x.put 0 (x.regs[2] - 1515))[0] = x.regs[2] - 1515 := by simp [View.put]
  simp only [ax]
  exact branch x

theorem lengthGuard (ip : x.pc = 0x206520) : StackOnly.RxRoute.Cert 3 x (Guarded x) := by
  refine .step (.fixed ip206520 rfl rfl rfl) ip trivial (fun _ => trivial) fun _ => ?_
  rw [lea_effect,ip]
  exact compareSize x

theorem shortReturn (ip : x.pc = 0x2066e8)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x209523) :
    StackOnly.RxRoute.Cert 2 x (Rejected x) := by
  apply StackOnly.RxRoute.Cert.atPc ip
  refine .step (.fixed ip2066e8 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.Form.xor32]
  refine StackOnly.RxRoute.Cert.retTo (.fixed ip2066ea rfl rfl rfl) 0x209523 (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,View.put] using stack
  · simpa [View.sp,View.reg,View.put] using ret
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put]
  · simp [View.sp,View.reg,View.put]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free.1,Ne.symm free.2]

theorem beginLoop (ip : x.pc = s.init) :
    StackOnly.RxRoute.Cert 2 x (fun y => Moved x s.head y ∧ y.regs[0] = s.index 0) := by
  cases s
  · apply StackOnly.RxRoute.Cert.atPc ip
    refine .step (.fixed ip20653e rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Side.init]
    refine .step (.fixed ip206545 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.nop,nopMemLen]
    refine .done ⟨⟨rfl,?_,rfl⟩,?_⟩
    · intro j hj free
      simp at free
      simp [Ne.symm free.1]
    · simp [Side.index,bump]
  · apply StackOnly.RxRoute.Cert.atPc ip
    refine .step (.fixed ip206581 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.xor32]
    refine .step (.fixed ip206583 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.nop,nopMemLen]
    refine .done ⟨⟨rfl,?_,rfl⟩,?_⟩
    · intro j hj free
      simp at free
      simp [Ne.symm free.1]
    · simp [Side.index,bump]

theorem loopGuard (ip : x.pc = s.head) (ax : x.regs[0] = s.index n) (h : n ≤ 5) :
    StackOnly.RxRoute.Cert 2 x (fun y => y.pc = (if n = 5 then s.finish else s.body) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  cases s
  · apply StackOnly.RxRoute.Cert.atPc ip
    refine .step (.fixed ip206550 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.compare8]
    refine StackOnly.RxRoute.Cert.jcc (.fixed ip206554 rfl rfl rfl) 0x206574 0x206556 (by decide +kernel) rfl (by decide) rfl
      (.done ⟨?_,rfl,rfl⟩)
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,ax]
    change (if Side.hop.index n = 4 then (0x206574 : Addr) else 0x206556) = _
    simp only [Side.hopIndex h,Side.finish,Side.body]
  · apply StackOnly.RxRoute.Cert.atPc ip
    refine .step (.fixed ip206590 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.compare8]
    refine StackOnly.RxRoute.Cert.jcc (.fixed ip206594 rfl rfl rfl) 0x2065b7 0x206596 (by decide +kernel) rfl (by decide) rfl
      (.done ⟨?_,rfl,rfl⟩)
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,ax]
    change (if Side.nic.index n = 5 then (0x2065b7 : Addr) else 0x206596) = _
    simp only [Side.nicIndex h,Side.finish,Side.body]

theorem lessFive (h : n < 5) :
    condHolds 2 (cmpSpec (bump n) 5) = true := by
  rw [Direct.PrepParams.cmp_jb,decide_eq_true_eq,bump,addr_nat (by omega)]
  exact h

theorem mismatch (ip : x.pc = s.miss) (cx : x.regs[1] = s.index (n+1)) (h : n < 5) :
    StackOnly.RxRoute.Cert s.extra x (Moved x 0x2066e8) := by
  cases s
  · have val : x.regs[1] = bump n := by
      rw [cx,Side.index,Side.plusOne,BitVec.add_sub_cancel]
    apply StackOnly.RxRoute.Cert.atPc ip
    refine .step (.fixed ip20656a rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.compare8,val]
    refine StackOnly.RxRoute.Cert.jcc32 (.fixed ip20656e rfl rfl rfl) 0x2066e8 0x206574 (by decide +kernel) rfl (by decide) rfl
      (.done ⟨?_,.refl _ _,rfl⟩)
    simp only [StatusFlags.ofRFLAGS_store]
    change (if condHolds 2 (cmpSpec (bump n) 5) then (0x2066e8 : Addr) else 0x206574) = _
    simp only [lessFive h,ite_true]
    rfl
  · have val : x.regs[1] - 1 = bump n := by
      rw [cx,Side.index,Side.plusOne,BitVec.add_sub_cancel]
    have dec (flags : StatusFlags) : (decSpec flags x.regs[1]).1 = bump n := val
    apply StackOnly.RxRoute.Cert.atPc ip
    refine .step (.fixed ip2065aa rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.dec64,dec]
    refine .step (.fixed ip2065ad rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [Direct.Form.compare8,dec]
    refine StackOnly.RxRoute.Cert.jcc32 (.fixed ip2065b1 rfl rfl rfl) 0x2066e8 0x2065b7 (by decide +kernel) rfl (by decide) rfl
      (.done ⟨?_,?_,rfl⟩)
    · simp only [StatusFlags.ofRFLAGS_store]
      change (if condHolds 2 (cmpSpec (bump n) 5) then (0x2066e8 : Addr) else 0x2065b7) = _
      simp only [lessFive h,ite_true]
      rfl
    · intro j hj free
      simp at free
      simp [Ne.symm free.2.1]

theorem compareAt (site : StackOnly.RxRoute.Away pc (compareByte pre r am)) (ip : x.pc = pc)
    (step : pc + bump (pre.length+2+am.tail.length) = pc')
    (hi : i < 22) (ea : x.ea am (pre.length+2+am.tail.length) = cfgPtr + bump i)
    (src : (x.reg r).setWidth 8 = EgressRun.Filter.octet f i)
    (cont : StackOnly.RxRoute.Cert n ⟨pc',x.regs,tested f i x,x.ram⟩ Q) :
    StackOnly.RxRoute.Cert (n+1) x Q := by
  refine .step site ip ?_ (fun _ => trivial) fun _ => ?_
  · change Inside Inputs (x.ea am (pre.length+2+am.tail.length)) 1
    rw [ea]
    exact config_safe i hi
  · simp only [compareByte,Effect.apply,Write.ram,ip,step,ea,src]
    exact cont

theorem firstBranch {disp : BitVec 32} (site : StackOnly.RxRoute.Away pc (Form.jcc32 5 disp))
    (hd : pc+6+disp.signExtend 64 = 0x2066e8) (hf : pc+6 = pass)
    (ip : y.pc = pc) (flags : y.flags = tested f i x)
    (keep : KeepsRegs [0,1,8] x.regs y.regs) (ram : y.ram = x.ram) :
    StackOnly.RxRoute.Cert 1 y (Probe f i pass x) := by
  refine StackOnly.RxRoute.Cert.jcc32 site 0x2066e8 pass hd hf (by decide) ip (.done ⟨?_,keep,ram⟩)
  simp only [flags,tested,StatusFlags.ofRFLAGS_store,neq_branch,same]
  have swap (b : Bool) : (if !b then (0x2066e8 : Addr) else pass) =
      if b then pass else 0x2066e8 := by cases b <;> rfl
  exact swap (EgressRun.Filter.octet f i == configured x.ram i)

theorem firstKeep (x : View) (v : Addr) : KeepsRegs [0,1,8] x.regs (x.put 0 v) := by
  intro j hj free
  simp at free
  simp [View.put,Ne.symm free.1]

theorem narrow (x : View) (v : BitVec 8) : ((x.put 0 (v.setWidth 64))[0]).setWidth 8 = v := by
  simp [View.put]

theorem endTest {disp : BitVec 8}
    (mov : StackOnly.RxRoute.Away pc (Form.move 0x48 0xc8)) (branch : StackOnly.RxRoute.Away pc' (Form.jcc 4 disp))
    (nextPc : pc+3 = pc') (dest : pc'+2+disp.signExtend 64 = s.head)
    (fall : pc'+2 = s.miss) (low : s.head.toNat < 2^30)
    (ip : y.pc = pc) (cx : y.regs[1] = s.index (n+1))
    (fl : y.flags = tested f (s.offset n) x)
    (keep : KeepsRegs [0,1,8] x.regs y.regs) (mem : y.ram = x.ram) :
    StackOnly.RxRoute.Cert 2 y (Iteration s f n x) := by
  refine .step mov ip trivial (fun _ => trivial) fun _ => ?_
  change StackOnly.RxRoute.Cert 1 ⟨y.pc+3,y.put 0 y.regs[1],y.flags,y.ram⟩ _
  rw [ip,nextPc]
  refine StackOnly.RxRoute.Cert.jcc branch s.head s.miss dest fall low rfl
    (.done ⟨⟨?_,?_,mem⟩,?_,?_⟩)
  · simp only [fl,tested,StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,same]
    rfl
  · intro j hj free
    have ne : 0 ≠ j := by simp at free; omega
    simp [View.put,ne,keep j hj free]
  · simp [View.put,cx]
  · simp [View.put,cx]

theorem incIndex {k : Nat} {Q : View → Prop} {b : BitVec 8}
    (lea : StackOnly.RxRoute.Away pc (Form.lea 0x48 1 (.base 0 (.d8 1)))) (nextPc : pc + 4 = pc')
    (ax : x.regs[0] = s.index n)
    (cont : StackOnly.RxRoute.Cert k (advanced x pc' b (s.index (n+1))) Q) :
    StackOnly.RxRoute.Cert (k+1) (EgressRun.Filter.loaded x pc b) Q := by
  refine .step lea rfl trivial (fun _ => trivial) fun _ => ?_
  have eq : (x.put 8 (b.setWidth 64))[0] = s.index n := by simp [View.put,ax]
  change StackOnly.RxRoute.Cert k (advanced x (pc+4) b ((x.put 8 (b.setWidth 64))[0]+1)) _
  rw [nextPc,eq,← Side.succ]
  exact cont

theorem indexedCompare {k : Nat} {Q : View → Prop}
    (site : StackOnly.RxRoute.Away pc (compareByte [0x44] 8 (.sib 7 (some 0) 0 (.d8 s.disp))))
    (step : pc+5 = pc') (ax : x.regs[0] = s.index n) (di : x.regs[7] = cfgPtr)
    (h : n < 5)
    (cont : ∀ y : View, y.pc = pc' → y.regs[1] = s.index (n+1) →
      y.flags = tested f (s.offset n) x → KeepsRegs [0,1,8] x.regs y.regs →
      y.ram = x.ram → StackOnly.RxRoute.Cert k y Q) :
    StackOnly.RxRoute.Cert (k+1) (advanced x pc (EgressRun.Filter.octet f (s.offset n)) (s.index (n+1))) Q := by
  refine compareAt (pc' := pc') (f := f) (i := s.offset n) site rfl step
    (Nat.lt_trans (s.fit h) (by decide)) ?_ ?_ ?_
  · let z := advanced x pc (EgressRun.Filter.octet f (s.offset n)) (s.index (n+1))
    change z.regs[7] + (z.regs[0] <<< (0 : Nat)) + s.disp.signExtend 64 = _
    have a : z.regs[7] = cfgPtr := by simp [z,advanced,View.put,di]
    have i : z.regs[0] = s.index n := by simp [z,advanced,View.put,ax]
    rw [a,i,s.address]
  · simp [View.reg,advanced,View.put]
  · refine cont _ rfl ?_ rfl ?_ rfl
    · simp [advanced]
    · intro j hj free
      simp at free
      simp [advanced,View.put,Ne.symm free.2.1,Ne.symm free.2.2]

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac
