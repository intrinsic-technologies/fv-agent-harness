import Harness.Proofs.ProcessToolsSites
import X86Proofs.Instructions.Push.Encode
import X86Proofs.Instructions.Pop.Encode

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ToolsTrace
open X86 X86Proofs
open JobChannel.Startup Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

inductive StackOp where
  | push (src : BitVec 4)
  | pop (dst : BitVec 4)
  | call (disp : BitVec 32)
  | ret

def StackOp.bytes : StackOp → List UInt8
  | .push s => encodePushR64 s
  | .pop d => encodePopR64 d
  | .call d => encodeCallRel32 d
  | .ret => [0xc3]

private def checkStack (x : Nat × StackOp) :=
  let (i,op) := x
  let ok := match op with
    | .call _ => liveIn (i+5) == 0
    | .pop d => d != 4
    | _ => true
  rawAt i == op.bytes && ok && (liveOut i &&& liveIn i == liveOut i)

structure StackSite (i : Nat) (op : StackOp) : Prop where
  raw : rawAt i = op.bytes
  pop : ∀ d, op = .pop d → d ≠ 4
  afterCall : ∀ d, op = .call d → liveIn (i+5) = 0
  flags : Enough (liveIn i) (liveOut i)

private theorem stackSite_of_checked {sites : List (Nat × StackOp)} (all : sites.all checkStack = true)
    {i : Nat} {op : StackOp} (atSite : (i,op) ∈ sites) : StackSite i op := by
  have check := List.all_eq_true.mp all _ atSite
  simp only [checkStack,Bool.and_eq_true,beq_iff_eq] at check
  refine ⟨check.1.1,?_,?_,check.2⟩
  · rintro d rfl
    simpa using check.1.2
  · rintro d rfl
    simpa using check.1.2

theorem StackSite.keep {i : Nat} {op : StackOp} (site : StackSite i op) (b : Nat)
    (h : (liveOut i).getLsbD b = true) : (liveIn i).getLsbD b = true :=
  site.flags.bit h

def callSites : List (Nat × StackOp) :=
  [(0xe, .call 0xd),
   (0x2e, .call 0x171d),
   (0x1ad, .call 0xe5e),
   (0x1b9, .call 0x16e2),
   (0x1d5, .call 0xe36),
   (0x1e4, .call 0xfa7),
   (0x6a6, .call 0x385),
   (0x6db, .call 0x8b0),
   (0x701, .call 0x88a),
   (0x71a, .call 0x871),
   (0x733, .call 0x858),
   (0x75c, .call 0x2cf),
   (0x7a9, .call 0x282),
   (0x7d9, .call 0x792),
   (0x7f8, .call 0x723),
   (0x901, .call 0x5ea),
   (0x927, .call 0x614),
   (0x979, .call 0x572),
   (0xcf9, .call 0x132),
   (0x1785, .call 0xfffff7e6),
   (0x17bf, .call 0xfffff7fc),
   (0x17e8, .call 0xfffff703),
   (0x182a, .call 0xa21),
   (0x185c, .call 0x96f),
   (0x18d4, .call 0xffffeb67),
   (0x190b, .call 0xfffff660),
   (0x1944, .call 0xfffff6e7),
   (0x1970, .call 0xfffff81b),
   (0x197b, .call 0xfffff9b0),
   (0x198a, .call 0xfffff801),
   (0x19a9, .call 0xfffff7e2),
   (0x19e1, .call 0x86a),
   (0x1a00, .call 0xfffff78b),
   (0x1a0f, .call 0xfffff77c),
   (0x1a1e, .call 0xfffff76d),
   (0x1aa8, .call 0xfffff763),
   (0x1ac6, .call 0xfffff6c5),
   (0x1adb, .call 0xfffff730),
   (0x1afa, .call 0x771),
   (0x1b42, .call 0xfffff649),
   (0x1b5c, .call 0x6ef),
   (0x1b93, .call 0xfffff5f8),
   (0x1ba2, .call 0xfffff5e9),
   (0x1bb8, .call 0xfffff933),
   (0x1bce, .call 0xfffff91d),
   (0x1be1, .call 0xfffff90a),
   (0x1bf0, .call 0xfffff59b),
   (0x1bfb, .call 0xfffff670),
   (0x1c0a, .call 0xfffff581),
   (0x1c16, .call 0xfffff655),
   (0x1c25, .call 0xfffff566),
   (0x1c43, .call 0x608),
   (0x1cf5, .call 0xfffff1f6),
   (0x1d4f, .call 0xfffff43c),
   (0x1d5a, .call 0xfffff5d1),
   (0x1d77, .call 0xfffff414),
   (0x1dd4, .call 0xfffff237),
   (0x1de3, .call 0x488),
   (0x1e46, .call 0xfffff2e5),
   (0x1e55, .call 0xfffff336),
   (0x1e6c, .call 0xfffff2bf),
   (0x1e86, .call 0xfffff0e5),
   (0x1ecc, .call 0x39f),
   (0x1f07, .call 0xfffff284),
   (0x1f27, .call 0x344),
   (0x1f92, .call 0x2b9),
   (0x1fb1, .call 0xfffff1da),
   (0x1fc0, .call 0xfffff1cb),
   (0x1fcf, .call 0xfffff1bc),
   (0x202a, .call 0xfffff161),
   (0x203f, .call 0xfffff2ec),
   (0x204e, .call 0xfffff13d),
   (0x2060, .call 0xfffff0cb),
   (0x207d, .call 0x1ee),
   (0x20b3, .call 0x198),
   (0x20cb, .call 0x180),
   (0x2182, .call 0xfffff009),
   (0x218d, .call 0xfffff19e),
   (0x219a, .call 0xfffff071),
   (0x21b2, .call 0xffffee79),
   (0x2209, .call 0xffffee22),
   (0x2230, .call 0x1b),
   (0x2287, .call 0xffffef04),
   (0x2296, .call 0xffffeef5),
   (0x22a5, .call 0xffffeee6),
   (0x22b4, .call 0xffffeed7),
   (0x22bf, .call 0xfffff06c),
   (0x22cc, .call 0xffffef3f),
   (0x22d4, .call 0xfffff2d7),
   (0x22df, .call 0xffffeeac)]

theorem call_site {i : Nat} {op : StackOp} (atSite : (i,op) ∈ callSites) :
    StackSite i op := by
  have all : callSites.all checkStack = true := by kernel_rfl
  exact stackSite_of_checked all atSite

def popSites : List (Nat × StackOp) :=
  [(0x426, .pop 3),
   (0x427, .pop 12),
   (0x429, .pop 13),
   (0x42b, .pop 14),
   (0x42d, .pop 15),
   (0x42f, .pop 5),
   (0xa16, .pop 3),
   (0xa17, .pop 12),
   (0xa19, .pop 13),
   (0xa1b, .pop 14),
   (0xa1d, .pop 15),
   (0xa1f, .pop 5),
   (0xe22, .pop 3),
   (0xe23, .pop 12),
   (0xe25, .pop 13),
   (0xe27, .pop 14),
   (0xe29, .pop 15),
   (0xe2b, .pop 5),
   (0xee7, .pop 5),
   (0xf10, .pop 5),
   (0xf3c, .pop 5),
   (0xf68, .pop 5),
   (0xf6d, .pop 5),
   (0xf8b, .pop 5),
   (0xfb9, .pop 5),
   (0x1004, .pop 5),
   (0x1023, .pop 5),
   (0x1119, .pop 3),
   (0x111a, .pop 14),
   (0x111c, .pop 15),
   (0x111e, .pop 5),
   (0x1181, .pop 5),
   (0x1201, .pop 5),
   (0x125c, .pop 5),
   (0x1328, .pop 5),
   (0x14e9, .pop 3),
   (0x14ea, .pop 5),
   (0x15a1, .pop 3),
   (0x15a2, .pop 14),
   (0x15a4, .pop 5),
   (0x15ef, .pop 5),
   (0x1626, .pop 5),
   (0x1657, .pop 5),
   (0x1676, .pop 5),
   (0x168f, .pop 5),
   (0x16a8, .pop 5),
   (0x16c1, .pop 5),
   (0x16d6, .pop 5),
   (0x16df, .pop 5),
   (0x16e8, .pop 5),
   (0x16f1, .pop 5),
   (0x16fa, .pop 5),
   (0x1703, .pop 5),
   (0x170c, .pop 5),
   (0x1715, .pop 5),
   (0x171e, .pop 5),
   (0x1727, .pop 5),
   (0x1730, .pop 5),
   (0x1739, .pop 5),
   (0x1742, .pop 5),
   (0x1887, .pop 3),
   (0x1888, .pop 12),
   (0x188a, .pop 13),
   (0x188c, .pop 14),
   (0x188e, .pop 15),
   (0x1890, .pop 5),
   (0x208f, .pop 3),
   (0x2090, .pop 12),
   (0x2092, .pop 13),
   (0x2094, .pop 14),
   (0x2096, .pop 15),
   (0x2098, .pop 5),
   (0x2242, .pop 3),
   (0x2243, .pop 12),
   (0x2245, .pop 14),
   (0x2247, .pop 15),
   (0x2249, .pop 5),
   (0x225f, .pop 5),
   (0x2316, .pop 3),
   (0x2317, .pop 14),
   (0x2319, .pop 5),
   (0x231f, .pop 3),
   (0x2320, .pop 14),
   (0x2322, .pop 5)]

theorem pop_site {i : Nat} {op : StackOp} (atSite : (i,op) ∈ popSites) :
    StackSite i op := by
  have all : popSites.all checkStack = true := by kernel_rfl
  exact stackSite_of_checked all atSite

def pushSites : List (Nat × StackOp) :=
  [(0x20, .push 5),
   (0x24, .push 15),
   (0x26, .push 14),
   (0x28, .push 13),
   (0x2a, .push 12),
   (0x2c, .push 3),
   (0x2d, .push 0),
   (0x440, .push 5),
   (0x444, .push 15),
   (0x446, .push 14),
   (0x448, .push 13),
   (0x44a, .push 12),
   (0x44c, .push 3),
   (0xa30, .push 5),
   (0xa34, .push 15),
   (0xa36, .push 14),
   (0xa38, .push 13),
   (0xa3a, .push 12),
   (0xa3c, .push 3),
   (0xe43, .push 5),
   (0xef0, .push 5),
   (0xf20, .push 5),
   (0xf40, .push 5),
   (0xf70, .push 5),
   (0xf90, .push 5),
   (0xfc0, .push 5),
   (0x1010, .push 5),
   (0x1039, .push 5),
   (0x103d, .push 15),
   (0x103f, .push 14),
   (0x1041, .push 3),
   (0x1042, .push 0),
   (0x1162, .push 5),
   (0x11e0, .push 5),
   (0x1247, .push 5),
   (0x1270, .push 5),
   (0x1330, .push 5),
   (0x1334, .push 3),
   (0x14f8, .push 5),
   (0x14fc, .push 14),
   (0x14fe, .push 3),
   (0x15b0, .push 5),
   (0x1750, .push 5),
   (0x1754, .push 15),
   (0x1756, .push 14),
   (0x1758, .push 13),
   (0x175a, .push 12),
   (0x175c, .push 3),
   (0x18a0, .push 5),
   (0x18a4, .push 15),
   (0x18a6, .push 14),
   (0x18a8, .push 13),
   (0x18aa, .push 12),
   (0x18ac, .push 3),
   (0x21d0, .push 5),
   (0x21d4, .push 15),
   (0x21d6, .push 14),
   (0x21d8, .push 12),
   (0x21da, .push 3),
   (0x2250, .push 5),
   (0x2270, .push 5),
   (0x2274, .push 14),
   (0x2276, .push 3)]

theorem push_site {i : Nat} {op : StackOp} (atSite : (i,op) ∈ pushSites) :
    StackSite i op := by
  have all : pushSites.all checkStack = true := by kernel_rfl
  exact stackSite_of_checked all atSite

def retSites : List (Nat × StackOp) :=
  [(0x430, .ret),
   (0xa20, .ret),
   (0xe2c, .ret),
   (0xee8, .ret),
   (0xf11, .ret),
   (0xf3d, .ret),
   (0xf69, .ret),
   (0xf6e, .ret),
   (0xf8c, .ret),
   (0xfba, .ret),
   (0x1005, .ret),
   (0x1024, .ret),
   (0x1111, .ret),
   (0x1122, .ret),
   (0x1186, .ret),
   (0x1206, .ret),
   (0x1261, .ret),
   (0x1329, .ret),
   (0x14eb, .ret),
   (0x15a5, .ret),
   (0x15f0, .ret),
   (0x1627, .ret),
   (0x1658, .ret),
   (0x1677, .ret),
   (0x1690, .ret),
   (0x16a9, .ret),
   (0x16c2, .ret),
   (0x16d7, .ret),
   (0x16e0, .ret),
   (0x16e9, .ret),
   (0x16f2, .ret),
   (0x16fb, .ret),
   (0x1704, .ret),
   (0x170d, .ret),
   (0x1716, .ret),
   (0x171f, .ret),
   (0x1728, .ret),
   (0x1731, .ret),
   (0x173a, .ret),
   (0x1743, .ret),
   (0x1891, .ret),
   (0x2099, .ret),
   (0x224a, .ret),
   (0x2260, .ret),
   (0x2323, .ret)]

theorem ret_site {i : Nat} {op : StackOp} (atSite : (i,op) ∈ retSites) :
    StackSite i op := by
  have all : retSites.all checkStack = true := by kernel_rfl
  exact stackSite_of_checked all atSite

end JobChannel.HTTPS.Agent.ToolsTrace
