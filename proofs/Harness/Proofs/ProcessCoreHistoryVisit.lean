import Harness.Proofs.ProcessCoreInterfaces

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Gate JobChannel.CoreTransfer
open _root_.JobChannel.Harness (Pipe)
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin_eq_pinned)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i : Nat} {s origin : CPU} {d : Pipe}
  {a : BitVec 64} {pre b : Bytes} {ed : Edition} {finish : Prop}

def AnsweredHistory (r : KernelRun) (k n i : Nat) (d : Pipe) (s : CPU) : Prop :=
  (Core.Unobserved (Pipes.processTape r k) i n ∧ ReadsWrites r k n) ∨
    ∃ j t v xs, i < j ∧ j ≤ n ∧ Core.Contact (Pipes.processTape r k) i j d xs ∧
      Core.Return d s t v xs ∧ ((j = n ∧ ReadsWrites r k n) ∨ Position r k n j t)

theorem Position.exchangeHistory (p : Position r k n i s) (trace : Scheduled r k n)
    (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin a (pre.length + b.length)) :
    AnsweredHistory r k n i d s := by
  rcases p.ready trace with done | ⟨j,idle,z,lt,go⟩
  · exact .inl ⟨done.unobserved trace (.inr p.user) (Nat.le_refl _),p.before.silent done⟩
  have code : CodeAt s [15,5] := fun u hu => (req.opcode _ (mem_codeRange _ _ u hu)).2
  have pair := aligned_iff.mp z.matched
  obtain ⟨call,pc⟩ := guestSyscall (boot_fixed r)
    (trace.covered.mono (show k+j+1 ≤ k+n by omega)) z.user go z.clear.singleStep pair.2 pair.1 code
  rw [pin_eq_pinned] at call
  have ep := z.endpoint trace req call
  have gap := idle.unobserved trace (.inr p.user) z.hi
  have lo := idle.1
  rcases next_visit trace.kernel trace.covered z.user with away | ⟨l,hi,after,visit⟩
  · have history : ReadsWrites r k n := by
      intro t first last issued
      rcases Nat.lt_trichotomy t (k+j) with before | eq | later
      · exact z.before _ first before issued
      · subst t
        rw [(z.matched.scalar_call req).1]
        unfold scalar
        split <;> simp
      · exact (away t later (by omega) ⟨issued.1,issued.2.1⟩).elim
    have endAt := awaiting trace.kernel trace.first trace.covered trace.view z.matched req sp sep
      call ep z.hi (fun t first last => away t first (by omega))
    rcases endAt with blank | ⟨t,xs,v,contact,ret⟩
    · exact .inl ⟨blank_join gap blank,history⟩
    exact .inr ⟨n,t,v,xs,by omega,Nat.le_refl _,contact_prepend gap contact,ret,.inl ⟨rfl,history⟩⟩
  have nextPC := pc.trans (congrArg (fun x : BitVec 64 => x+2) z.matched.ip.symm)
  obtain ⟨t,xs,contact,ret,next⟩ := z.returned trace req sp sep call ep hi visit nextPC
  exact .inr ⟨l,t,_,xs,by omega,hi,contact_prepend gap contact,ret,.inr next⟩

def TransferVisitsWith (r : KernelRun) (k n : Nat) (ed : Edition) (finish : Prop) : Prop :=
  ∀ {i off ret : Nat} {caller a : CPU} {d : Pipe} {x : BitVec 64} {data : Bytes},
    Position r k n i a →
    Invocation (Built.image ed) caller a off ret [] d x data →
    Window.Span Slot2.pages x.toNat data.length →
    (d.writes = false → Virtual.Separate a x data.length) →
    Compiled.incoming (pcAt ret) = 0 →
    (Core.Unobserved (Pipes.processTape r k) i n ∧ finish) ∨
      ∃ j z back payload, i < j ∧ j ≤ n ∧
        (∀ left : List Signal, (back = false → left = []) → ∃ used : List Signal,
          Core.Visit (Pipes.processTape r k) a d i a (used ++ left) j z left back payload) ∧
        ((j = n ∧ finish) ∨ (back = true ∧ Position r k n j z))

theorem TransferVisitsWith.forget (h : TransferVisitsWith r k n ed finish) :
    TransferVisits r k n ed := by
  intro i off ret caller a d x data pos inv sp sep dead
  rcases h pos inv sp sep dead with stop | ⟨j,z,back,payload,lo,hi,run,last⟩
  · exact .inl stop.1
  exact .inr ⟨j,z,back,payload,lo,hi,run,last.imp_left And.left⟩

theorem TransferVisits.trivial (h : TransferVisits r k n ed) :
    TransferVisitsWith r k n ed True := by
  intro i off ret caller a d x data pos inv sp sep dead
  rcases h pos inv sp sep dead with stop | ⟨j,z,back,payload,lo,hi,run,last⟩
  · exact .inl ⟨stop,True.intro⟩
  exact .inr ⟨j,z,back,payload,lo,hi,run,last.imp_left fun eq => ⟨eq,True.intro⟩⟩

def ControllerTransferHistories : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {ed : Edition}
    {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop},
    Scheduled r k n → SlotTransportFor forms → Supported r forms →
      TransferVisitsWith r k n ed (ReadsWrites r k n)

end JobChannel.HTTPS.Agent.ProcessCore
