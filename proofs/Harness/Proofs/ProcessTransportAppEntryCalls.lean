import Harness.Proofs.ProcessTransportAppEntryConfig
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessTransportCursorForeign
import Harness.Proofs.ProcessTransportInitSequence
import Harness.Proofs.SpecBridge.ServiceSecurity
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline (WireFromTls PinnedRun TlsLibraryContractAt mbedCode mbedArguments)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (setupOpOfProof setupOp_input_iff_of
  setupOp_success_iff_of)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v : Slot.CPU} {op : SetupOp} {r : KernelRun} {i j k t n : Nat}

theorem firstOfCall (cut : Horizon r k t) (lt : k < t) :
    Kernel.Spec.Guarantees.FirstUser r.state k := by
  have start := _root_.Harness.Proofs.ProcessCut.start r t
  rw [← cut.first] at start
  exact start.2.resolve_right fun bad => (Nat.ne_of_lt lt) bad.1

theorem sourceAt (b : Boundary r n s) {x : Word} {bs : Bytes} (h : ByteSource s x bs) :
    ByteSource (Slot.cpu r n) x bs := by
  refine ⟨fun i lt => b.liftChange.read (h.read i lt),?_⟩
  intro i lt
  rw [b.bytes]
  exact h.data i lt

theorem tableAt (b : Boundary r n s) {x v : Word} (h : TableWord s x v) :
    TableWord (Slot.cpu r n) x v := by
  refine ⟨b.liftChange.read h.1,Eq.trans ?_ h.2⟩
  apply memLoad_congr
  intro i _
  unfold memByte
  rw [b.bytes]

theorem sampledInput (b : Boundary r n s) (allow : direct op = true) (h : op.input s) :
    (setupOpOfProof op).input (slotCpu r n) := by
  apply (setupOp_input_iff_of op _).mpr
  change op.input (Slot.cpu r n)
  have a := b.liftGpr 7
  have c := b.liftGpr 6
  have d := b.liftGpr 2
  have e := b.liftGpr 1
  have f := b.liftGpr 8
  cases op <;> simp [direct] at allow
  all_goals simp only [SetupOp.input,a,c,d,e,f] at h ⊢
  case auth =>
    have read := Secure.loadAbove (x := configAddr) (n := 64) b.liftChange
      (by decide) (by decide)
    exact ⟨h.1,h.2.1,read.trans h.2.2⟩
  case r1 => exact ⟨h.1,h.2.1,h.2.2.1,sourceAt b h.2.2.2⟩
  case r4 => exact ⟨h.1,h.2.1,h.2.2.1,sourceAt b h.2.2.2⟩
  case protocols =>
    exact ⟨h.1,h.2.1,tableAt b h.2.2.1,tableAt b h.2.2.2.1,sourceAt b h.2.2.2.2⟩
  case hostname => exact ⟨h.1,h.2.1,sourceAt b h.2.2⟩
  all_goals exact h

theorem sampledSuccess (b : Boundary r n s) (allow : direct op = true) (h : op.success s) :
    (setupOpOfProof op).success (slotCpu r n) := by
  apply (setupOp_success_iff_of op _).mpr
  have reg : dword (Slot.cpu r n) 0 = dword s 0 :=
    congrArg (fun x : Word => x.setWidth 32) (b.liftGpr 0)
  change op.success (Slot.cpu r n)
  cases op <;> simp [direct] at allow
  all_goals simp only [SetupOp.success,reg] at h ⊢ <;> exact h

theorem directFacts (allow : direct op = true) :
    (setupOpOfProof op).fn.pc = op.fn.pc ∧
    (setupOpOfProof op).fn.transport = false ∧
    mbedCode (pcAt op.fn.pc) ∧ WithoutBio (setupOpOfProof op).fn := by
  cases op <;> simp [direct] at allow
  all_goals unfold mbedCode <;> decide

theorem notLibrary (p : Setup.State s i) (below : i < 0x1519) : ¬ mbedCode s.RIP := by
  have small : (pcAt i).toNat < 0x100004c6e := by
    change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 i).toNat < _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  rw [p.rip]
  intro h
  simp only [mbedCode,_root_.Harness.Spec.Headline.mbedPc,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.not_le_of_gt small h.1

theorem sampled (p : Setup.State s i) (push : Pushed s u op.fn.pc (pcAt j))
    (allow : direct op = true) (h : op.input u) (lo : 0x13d4 ≤ j) (hi : j ≤ 0x1519)
    (b : Boundary r n u) :
    mbedArguments (setupOpOfProof op).fn (slotCpu r n) ∧
    ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r n)) := by
  refine ⟨⟨(directFacts allow).2.1,.inr (.inl ⟨setupOpOfProof op,rfl,sampledInput b allow h⟩)⟩,?_⟩
  have top : Kernel.Spec.Machine.stackTop (slotCpu r n) = pcAt j :=
    b.projection.top.trans (p.toPoint.push push).1.bank.top
  rw [top]
  unfold CallbackSite
  have addr : (pcAt j).toNat = 0x100000000 + j := by
    change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat = _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  omega

theorem restore (p : Setup.State s i) (push : Pushed s u op.fn.pc (pcAt j))
    (allow : direct op = true) (same : SameTransport u v)
    (back : LibraryReturn (setupOpOfProof op).fn u v) :
    Setup.State v j ∧ Kept s v ∧ Setup.Saved s v ∧ SameTransport s v := by
  obtain ⟨entry,delta,flags,dist⟩ := p.toPoint.push push
  have room : (stackPtr u).toNat ≤ (stackPtr s).toNat := by omega
  have d := delta.join ((back.ordinary (directFacts allow).2.2.2.1).widen room)
  have popped : stackPtr u + 8 = stackPtr s := by
    rw [push.sp,pushAddr,BitVec.sub_add_cancel]
  have sp : stackPtr v = stackPtr s := back.back.2.trans popped
  have keep := thenKept (singleKept push.keep) back.result.1
  have saved := Setup.Saved.stable d sp (flags.then back.flags)
  exact ⟨p.carry saved back.ready (back.back.1.trans entry.bank.top)
    ((keep 3 (by decide)).trans p.bx) (keep 14 (by decide)) (keep 5 (by decide)),
    keep,saved,(stackWrite p.toPoint push).trans same⟩

theorem initSaved (stage : Init.Stage s u i) : Setup.Saved s u :=
  .stable stage.delta stage.sp stage.flags

def wireRules {ed : JobChannel.Controller.Edition} (offline : OfflineCalls)
    (cfg : FilterConfig) (z : Socket) (pin : PinnedRun r ed) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (tls : TlsLibraryContractAt r t)
    (key : Main.bootKey r k ≠ none) : Rules where
  visit n a := Linked r k n t cfg z a
  halt := WireFromTls r t
  history n m _ := n ≤ m
  prior _ _ := True
  advance _ _ := True.intro
  beforeStart lo hi _ := Nat.le_trans lo hi
  append lo hi _ _ := Nat.le_trans lo hi
  walk := by
    intro n a b link seg
    rcases link.serviceWalk cut view forms seg.walk.service with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,le,last,le⟩
  invoke := by
    intro n a b i j op link p call step args allowed src lo hi _ _
    obtain ⟨addr,_,code,nobio⟩ := directFacts allowed
    rcases link.foreignEdge (f := (setupOpOfProof op).fn) cut view forms step
      (by rw [addr]; exact call.rip) (notLibrary p src) (by rw [call.rip]; exact code)
      with done | ⟨l,le,edge⟩
    · exact .inl done
    obtain ⟨input,outer⟩ := sampled p call allowed args lo hi edge.after.toBoundary
    have first := firstOfCall cut (by have := edge.after.bound; omega)
    have inside := edge.enter first key input outer
    rcases offline pin cut view tls forms edge.after inside outer nobio with
      done | ⟨m,u,lt,last,same,_,back⟩
    · exact .inl done
    obtain ⟨q,keep,d,transport⟩ := restore p call allowed same back
    exact .inr ⟨m,u,by omega,last,q,keep,d,transport,fun _ => by omega⟩
  init := by
    intro n a link p
    rcases Init.sequence p cut view forms link with done | ⟨m,u,lt,last,stage⟩
    · exact .inl done
    exact .inr ⟨m,u,Nat.le_of_lt lt,last,stage.state,initSaved stage,stage.same,Nat.le_of_lt lt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
