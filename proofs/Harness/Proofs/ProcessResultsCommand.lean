import Harness.Proofs.ProcessToolsSample
import Harness.Proofs.ProcessResultsOutput
import Harness.Proofs.ProcessResultsRoute
import Harness.Proofs.ProcessResultsCalls
import Harness.Proofs.ProcessToolsBuffers

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call Next)

abbrev Live := List ResultIO.Event → Nat → CPU → Prop

structure Entry (s : CPU) (f : Frame) (a : Tools.Action) : Prop where
  prepared : Tools.prepare f = some a
  size : f.body.length ≤ argsMax
  ready : ReadyToStep s
  ip : s.RIP = pcAt (ToolsElf.target a.tool)
  buf : PartialReply s []
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  space : StackRoom s
  bp : gpr s 5 = stackPtr s + 0xc0
  tag : (gpr s 3).toNat = f.tag.toNat
  first : Resident s.external 0x10002c0d0 (ToolsArgs.outputs a).first
  second : Resident s.external 0x100040220 (ToolsArgs.outputs a).second
  value : Resident s.external 0x100030210 (ToolsArgs.outputs a).value

def destinations (s : CPU) (i : Nat) : Prop :=
  let a := gpr s 7
  let b := gpr s 6
  let c := (gpr s 2).toNat
  match (gpr s 0).toNat with
  | 0 | 11 => SpanAt b (min c 4096) i
  | 8 => SpanAt b 32 i
  | 24 => SpanAt b 4 i
  | 27 => SpanAt a 8 i
  | 30 => SpanAt a (8 * min b.toNat 32) i
  | _ => False

structure Request (s : CPU) (pc : Nat) : Prop where
  ready : ReadyToStep s
  image : Loaded s.external
  ip : s.RIP = pcAt pc
  instruction : pc ∈ [0x1072,0x10a4,0x1929,0x1954,0x1a42,0x1a8a,0x1b17,
    0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1d9a,0x1dc8,0x1e07,0x1ee8,
    0x1ff2,0x20f0,0x225d]
  number : (gpr s 0).toNat ∈ [0,1,4,5,8,10,11,15,22,24,27,30]
  notChannel : gpr s 0 = 0 ∨ gpr s 0 = 1 → gpr s 7 = 2
  data : ∀ i, destinations s i →
    (0x10000c020 ≤ i ∧ i < 0x100047000) ∨ (0x103ef0000 ≤ i ∧ i < 0x103ff0000)

structure Resume (r : KernelRun) (k n : Nat) (e : ResultIO.Event) (s t : CPU) (pc : Nat) : Prop where
  lo : k ≤ e.issue
  hi : e.resume ≤ k+n
  call : Call large r.state 1 e.issue
  next : Next r.state 1 e.issue e.resume
  before : ProcessTools.Sample r e.issue 1 s
  after : At r e.resume 1 t
  maps : ProcessTools.Mappings (r.state e.resume) 1
  ready : ReadyToStep t
  ip : t.RIP = pcAt (pc+2)
  frame : Changed s.external t.external (destinations s)
  kept : ∀ d : Reg, d.toNat < 16 → d ≠ 0 → d ≠ 1 → d ≠ 11 → gpr t d = gpr s d
  result : (gpr t 0).toInt = e.code r

structure Session (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action) (live : Live) : Prop where
  past : ∀ {es j s}, live es j s → Past r k j i f es
  accepted : ∀ {es j s}, live es j s → ToolIO.Accepted r k j i f a
  bound : ∀ {es j s}, live es j s → j ≤ k+n
  here : ∀ {es j s}, live es j s → ProcessTools.Sample r j 1 s
  maps : ∀ {es j s}, live es j s → ProcessTools.Mappings (r.state j) 1
  route : ∀ {es j s t}, live es j s → Route s t → ∃ l, j ≤ l ∧ live es l t
  resume : ∀ {es j s pc}, live es j s → Request s pc →
    ∃ e t, j ≤ e.issue ∧ live es e.issue s ∧ Resume r k n e s t pc ∧ live (es ++ [e]) e.resume t

def Command (r : KernelRun) (k n : Nat) (tool : Tool) : Prop :=
  ∀ {i f a live j s}, Session r k n i f a live → a.tool = tool →
    live [] j s → Entry s f a →
    ∃ es l t o, j ≤ l ∧ live es l t ∧ ResultIO.Invoke r k a es o ∧
      Output s t (ResultIO.formatted a o)

end JobChannel.HTTPS.Agent.ProcessResults
