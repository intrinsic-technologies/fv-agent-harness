import Harness.Proofs.HighMainBoot
import Harness.Proofs.HighMainBootProtectReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
namespace BootTime
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Code (low flagByte)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s root origin : Slot.CPU} {p file : ByteArray}

private theorem initFlag (h : At s 0x49c0) :
    ∃ t, ProtectedPath s t 0x49d3 ∧ low t 13 = flagByte (Code.disabled s) ∧
      gpr t 9 = gpr s 0 ∧ Keep s t [0,9,13] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op49c0 h.wide) 0x49c3 9 (gpr s 0)
    (pinned49c0 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,f⟩ := pa.plain (op := op49c3 h.wide) 0x49c6
    (pinned49c3 h.wide) pa.ip rfl rfl
  have first : cond b 4 = (dword s 15 == 0) := by
    have z : (CoreTransfer.status b).ZF = ((dword a 15 &&& dword a 15) == 0) := f.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,ga]; rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op49c6 h.wide) 0x49c9 0
    (mergeGPR 8 (flagByte (cond b 4)) (gpr b 0)) (pinned49c6 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,g⟩ := pc.plain (op := op49c9 h.wide) 0x49cc
    (pinned49c9 h.wide) pc.ip rfl rfl
  have second : cond d 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status d).ZF = ((gpr c 9 &&& gpr c 9) == 0) := g.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,gc,gb,ga]; rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op49cc h.wide) 0x49d0 13
    (mergeGPR 8 (flagByte (cond d 4)) (gpr d 13)) (pinned49cc h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op49d0 h.wide) 0x49d3 13
    (mergeGPR 8 (low e 13 ||| low e 0) (gpr e 13)) (pinned49d0 h.wide) pe.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,ge,gd,gc,gb,ga]; rfl,?_⟩
  · have h13 : low e 13 = flagByte (gpr s 0 == 0) := by
      rw [low,ge,second]; exact setWidth_mergeGPR8 _ _
    have h0 : low e 0 = flagByte (dword s 15 == 0) := by
      rw [low,ge,gd,gc,first]; exact setWidth_mergeGPR8 _ _
    rw [low,gt,h13,h0,setReg,ite_eq_left rfl,setWidth_mergeGPR8,Code.disabled]
    cases dword s 15 == 0 <;> cases gpr s 0 == 0 <;> rfl
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1,ite_eq_right ok.2.2]

private theorem initLoop (h : At s 0x49d3) :
    ∃ t, ProtectedPath s t 0x49e9 ∧ gpr t 10 = 0 ∧ gpr t 12 = 0x2000000 ∧
      gpr t 14 = 0x1000 ∧ gpr t 15 = 0x100de7db0 ∧ Keep s t [10,12,14,15] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op49d3 h.wide) 0x49d6 10
    ((dword s 10 ^^^ dword s 10).setWidth 64) (pinned49d3 h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at ga
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op49d6 h.wide) 0x49dc 12 0x2000000
    (pinned49d6 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op49dc h.wide) 0x49e2 14 0x1000
    (pinned49dc h.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op49e2 h.wide) 0x49e9 15 0x100de7db0
    (pinned49e2 h.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  all_goals try rw [gt,gc,gb,ga]; rfl
  intro i ok
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  rw [gt,gc,gb,ga]
  simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1,ite_eq_right ok.2.2.1,ite_eq_right ok.2.2.2]

private theorem readStart (h : At s 0x49e9) :
    ∃ t, ProtectedPath s t 0x49ec ∧ gpr t = setReg (gpr s) 8 0 := by
  obtain ⟨t,p,g⟩ := (ProtectedPath.start h).edit (op := op49e9 h.wide) 0x49ec 8
    ((dword s 8 ^^^ dword s 8).setWidth 64) (pinned49e9 h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at g
  exact ⟨t,p,g⟩

theorem protectedRead (clock : ProtectedClock) (l : Code.Launched root origin s p file) :
    ∃ x y a : Slot.CPU, ProtectedWalk s a ∧ CertClockCall x y a 0x49c0 ∧
      Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat ∧
      ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {v : Clock.Reading},
        env.syscall a b → Clock.Response a b v →
        ∃ u, ProtectedWalk b u ∧ Code.FirstRead env root s u p file v := by
  have h := l.here
  obtain ⟨x,path,reg⟩ := (ProtectedPath.start h).edit (op := op49b8 h.wide) 0x49bb 15
    ((dword s 0).setWidth 64) (pinned49b8 h.wide) h.ip rfl rfl
  have sp : stackPtr x = stackPtr s := by change gpr x 4 = _; rw [reg]; rfl
  have pos : Saved x 0x49bb 6 [] := ⟨path.mapped,h.wide,path.ready,path.ip,
    (l.frame.saved (n := 6) h (by decide)).bank.same sp path.mem⟩
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat := by rw [sp]; exact l.frame.high
  obtain ⟨y,a,call,callWalk,resume⟩ := clock (i := 0x49bb) (j := 0x49c0) (Or.inl ⟨rfl,rfl⟩) pos high
  refine ⟨x,y,a,path.safe.join callWalk,call,high,?_⟩
  intro env b v edge reply
  obtain ⟨c,back,after⟩ := resume (env := env) edge reply
  have bp : gpr c 5 = gpr s 5 := by rw [back.saved 5 (by decide),reg]; rfl
  have ch : Binary.Change s c ((stackPtr s).toNat-48) (stackPtr s).toNat := by
    have delta := back.delta
    rw [sp] at delta
    exact (Binary.Change.still path.mem).then delta
  have frame := l.frame.move ch (by rw [←l.frame.dist]; omega) (back.sp.trans sp) bp
  have code : dword c 15 = Launch.Machine.flag32 (Page.parse p file).isSome := by
    rw [dword,back.saved 15 (by decide),reg,setReg,ite_eq_left rfl,l.answer,
      BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have reject : Code.disabled c = Code.failed p file v := by
    rw [Code.disabled,code,back.answer,Code.failed]
    cases (Page.parse p file).isSome <;> rfl
  obtain ⟨d,pd,disabled',time,kd⟩ := initFlag (savedAt back.frame)
  obtain ⟨e,pe,turn,budget,cap,query,ke⟩ := initLoop pd.toAt
  obtain ⟨t,pt,gt⟩ := readStart pe.toAt
  have last := (pd.join pe).join pt
  refine ⟨t,after.join last.safe,⟨a,b,Secure.Mixed.prepend path.walk.forget
    (back.path.append last.walk.forget),call.request.pos,reply⟩,
    frame.still last.forget ?_ ?_,pt.toAt,?_,?_,?_,?_,?_,?_,?_,ch.then (.still last.mem)⟩
  · rw [gt]; exact (ke _ (by decide)).trans (kd _ (by decide))
  · rw [gt]; exact (ke _ (by decide)).trans (kd _ (by decide))
  · rw [Code.Port.used,dword,gt]; rfl
  · rw [gt]; exact budget
  · rw [gt]; exact turn
  · rw [gt]; exact cap
  · rw [gt]; exact query
  · rw [gt]; exact (ke _ (by decide)).trans (time.trans back.answer)
  · have r13 : gpr t 13 = gpr d 13 := by rw [gt]; exact ke _ (by decide)
    rw [low,r13,←low,disabled',reject]

end BootTime

theorem protectedBoot (clock : ProtectedClock) : ProtectedBoot := by
  intro r k s root u v guest cold launch entry mac
  obtain ⟨x,y,a,path,call,high,resume⟩ := BootTime.protectedRead clock launch
  refine ⟨x,y,a,path,call,high,?_⟩
  intro env b value trap response
  obtain ⟨t,after,first⟩ := resume (env := env) trap response
  obtain ⟨head,empty,rest,supply,loaded⟩ := firstHeader guest cold launch entry mac first
  exact ⟨t,after,head,empty,rest,supply,loaded,first⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
