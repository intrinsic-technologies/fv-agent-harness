import Harness.Proofs.ToolsInstall
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.MovStore
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ToolsEffects
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.Controller (word natWord natWord32 widen32 shrink32)
open _root_.JobChannel.Harness (Frame literal)
open _root_.JobChannel.Harness.Tools (Action UnderWork)
open _root_.JobChannel.Harness.Workspace (Attempt Choices Request)

def body18a0 : Region := ⟨0x18a0,
   [0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x48,0x81,0xec,
    0x98,0x00,0x00,0x00,0x89,0xf2,0x89,0xfb,0x48,0x8d,0x35,0x11,0xa8,0x01,0x00,0x48,
    0x8d,0x0d,0x0a,0xa8,0x02,0x00,0x4c,0x8d,0x05,0x53,0xe9,0x03,0x00,0x4c,0x8d,0x0d,
    0x3c,0xe9,0x02,0x00,0xe8,0x67,0xeb,0xff,0xff,0x85,0xc0,0x0f,0x84,0xba,0x00,0x00,
    0x00,0x83,0xfb,0x02,0x0f,0x8f,0xc9,0x00,0x00,0x00,0x85,0xdb,0x0f,0x84,0x3d,0x01,
    0x00,0x00,0x83,0xfb,0x01,0x0f,0x84,0x8c,0x04,0x00,0x00,0x83,0xfb,0x02,0x0f,0x85,
    0x31,0x03,0x00,0x00,0x48,0x8d,0x3d,0x05,0xe9,0x02,0x00,0xe8,0x60,0xf6,0xff,0xff,
    0x49,0x89,0xc0,0x48,0x8d,0x3d,0xb6,0xa7,0x02,0x00,0xbe,0x41,0x02,0x00,0x00,0xba,
    0xa4,0x01,0x00,0x00,0xb8,0x04,0x00,0x00,0x00,0x0f,0x05,0x48,0x89,0xc3,0x48,0x85,
    0xc0,0x0f,0x88,0xfa,0x05,0x00,0x00,0x48,0x8d,0x35,0xd2,0xe8,0x02,0x00,0x48,0x89,
    0xdf,0x4c,0x89,0xc2,0xe8,0xe7,0xf6,0xff,0xff,0x49,0x89,0xc6,0xb8,0x05,0x00,0x00,
    0x00,0x48,0x89,0xdf,0x0f,0x05,0x4d,0x85,0xf6,0x0f,0x88,0x81,0x06,0x00,0x00,0x48,
    0x8d,0x1d,0x9a,0xa6,0x00,0x00,0x48,0x8d,0x35,0xa8,0x17,0x00,0x00,0x48,0x89,0xdf,
    0xe8,0x1b,0xf8,0xff,0xff,0x48,0x89,0xdf,0x4c,0x89,0xf6,0xe8,0xb0,0xf9,0xff,0xff,
    0x48,0x8d,0x35,0x23,0x18,0x00,0x00,0x48,0x89,0xdf,0xe8,0x01,0xf8,0xff,0xff,0x48,
    0x8d,0x35,0x3a,0xa7,0x02,0x00,0xe9,0x87,0x02,0x00,0x00,0x48,0x8d,0x3d,0x5e,0xa6,
    0x00,0x00,0x48,0x8d,0x35,0x9a,0x18,0x00,0x00,0xe8,0xe2,0xf7,0xff,0xff,0xe9,0xcf,
    0x06,0x00,0x00,0x83,0xfb,0x03,0x0f,0x84,0x90,0x01,0x00,0x00,0x83,0xfb,0x04,0x0f,
    0x84,0xba,0x04,0x00,0x00,0x83,0xfb,0x05,0x0f,0x85,0x67,0x02,0x00,0x00]⟩

theorem body18a0Found : body18a0.found image := sectionAt (by decide +kernel)

def body19ce : Region := ⟨0x19ce,
   [0x48,0x8d,0x35,0xfb,0xa6,0x02,0x00,0x48,0x8d,0x15,0x44,0xe8,0x03,0x00,0xbf,0x0f,
    0x00,0x00,0x00,0xe8,0x6a,0x08,0x00,0x00,0x48,0x85,0xc0,0x0f,0x88,0x51,0x05,0x00,
    0x00,0x48,0x8d,0x1d,0x0a,0xa6,0x00,0x00,0x48,0x8d,0x35,0x25,0x18,0x00,0x00,0x48,
    0x89,0xdf,0xe8,0x8b,0xf7,0xff,0xff,0x48,0x8d,0x35,0xc4,0xa6,0x02,0x00,0x48,0x89,
    0xdf,0xe8,0x7c,0xf7,0xff,0xff,0x48,0x8d,0x35,0x7f,0x17,0x00,0x00,0x48,0x89,0xdf,
    0xe8,0x6d,0xf7,0xff,0xff,0x48,0x8d,0x35,0xf6,0xe7,0x03,0x00,0xe9,0xf3,0x01,0x00,
    0x00,0x48,0x8d,0x3d,0x9a,0xa6,0x02,0x00,0x45,0x31,0xff,0xb8,0x04,0x00,0x00,0x00,
    0x31,0xf6,0x31,0xd2,0x0f,0x05,0x49,0x89,0xc6,0x48,0x85,0xc0,0x0f,0x88,0x72,0x04,
    0x00,0x00,0xb8,0x01,0x00,0x00,0x00,0x48,0x89,0x45,0xc8,0x4c,0x8d,0x3d,0xf0,0xe8,
    0x03,0x00,0x4c,0x8d,0x2d,0x99,0xa5,0x00,0x00,0xeb,0x11,0x0f,0x1f,0x80,0x00,0x00,
    0x00,0x00,0xb0,0x01,0x84,0xc0,0x0f,0x84,0x95,0x00,0x00,0x00,0xba,0x00,0x20,0x00,
    0x00,0xb8,0x0b,0x00,0x00,0x00,0x4c,0x89,0xf7,0x4c,0x89,0xfe,0x0f,0x05,0x49,0x89,
    0xc4,0x48,0x85,0xc0,0x78,0x5c,0x74,0x6f,0x31,0xdb,0xeb,0x21,0x66,0x0f,0x1f,0x44,
    0x00,0x00,0x4c,0x89,0xef,0xbe,0x0a,0x00,0x00,0x00,0xe8,0x63,0xf7,0xff,0xff,0x42,
    0x0f,0xb7,0x44,0x3b,0x08,0x48,0x01,0xc3,0x4c,0x39,0xe3,0x7d,0xb5,0x4a,0x8d,0x34,
    0x3b,0x48,0x83,0xc6,0x0b,0x4c,0x89,0xef,0xe8,0xc5,0xf6,0xff,0xff,0x42,0x80,0x7c,
    0x3b,0x0a,0x04,0x75,0xcd,0x4c,0x89,0xef,0xbe,0x2f,0x00,0x00,0x00,0xe8,0x30,0xf7,
    0xff,0xff,0xeb,0xbe,0x66,0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,
    0x00,0x00,0x48,0x8d,0x3d,0xfb,0x15,0x00,0x00,0x4c,0x89,0xe6,0xe8,0x71,0x07,0x00,
    0x00,0x31,0xc0,0x48,0x89,0x45,0xc8,0x31,0xc0,0x84,0xc0,0x0f,0x85,0x6b,0xff,0xff,
    0xff,0xb8,0x05,0x00,0x00,0x00,0x4c,0x89,0xf7,0x0f,0x05,0x4c,0x8b,0x7d,0xc8,0x45,
    0x85,0xff,0x0f,0x84,0x5f,0x05,0x00,0x00,0x48,0x83,0x3d,0xda,0xa4,0x00,0x00,0x00,
    0x0f,0x85,0x51,0x05,0x00,0x00,0x48,0x8d,0x3d,0xc5,0xa4,0x00,0x00,0x48,0x8d,0x35,
    0xcb,0x14,0x00,0x00,0xe8,0x49,0xf6,0xff,0xff,0xe9,0x39,0x05,0x00,0x00]⟩

theorem body19ceFound : body19ce.found image := sectionAt (by decide +kernel)

def body1b4c : Region := ⟨0x1b4c,
   [0x48,0x8d,0x35,0x7d,0xa5,0x02,0x00,0x48,0x8d,0x55,0x80,0xbf,0x08,0x00,0x00,0x00,
    0xe8,0xef,0x06,0x00,0x00,0x48,0x85,0xc0,0x0f,0x88,0xa7,0x03,0x00,0x00,0xb8,0x00,
    0xf0,0x00,0x00,0x23,0x45,0x90,0x3d,0x00,0x40,0x00,0x00,0x48,0x8d,0x05,0x5b,0x17,
    0x00,0x00,0x48,0x8d,0x35,0x88,0x17,0x00,0x00,0x48,0x0f,0x44,0xf0,0x48,0x8d,0x1d,
    0x70,0xa4,0x00,0x00,0x48,0x89,0xdf,0xe8,0xf8,0xf5,0xff,0xff,0x48,0x8d,0x35,0x93,
    0x16,0x00,0x00,0x48,0x89,0xdf,0xe8,0xe9,0xf5,0xff,0xff,0x8b,0x75,0x90,0xc1,0xee,
    0x06,0x83,0xe6,0x07,0x48,0x89,0xdf,0xba,0x01,0x00,0x00,0x00,0xe8,0x33,0xf9,0xff,
    0xff,0x8b,0x75,0x90,0xc1,0xee,0x03,0x83,0xe6,0x07,0x48,0x89,0xdf,0xba,0x01,0x00,
    0x00,0x00,0xe8,0x1d,0xf9,0xff,0xff,0x8b,0x75,0x90,0x83,0xe6,0x07,0x48,0x89,0xdf,
    0xba,0x01,0x00,0x00,0x00,0xe8,0x0a,0xf9,0xff,0xff,0x48,0x8d,0x35,0xc8,0x15,0x00,
    0x00,0x48,0x89,0xdf,0xe8,0x9b,0xf5,0xff,0xff,0x8b,0x75,0x94,0x48,0x89,0xdf,0xe8,
    0x70,0xf6,0xff,0xff,0x48,0x8d,0x35,0x18,0x14,0x00,0x00,0x48,0x89,0xdf,0xe8,0x81,
    0xf5,0xff,0xff,0x48,0x8b,0x75,0x98,0x48,0x89,0xdf,0xe8,0x55,0xf6,0xff,0xff,0x48,
    0x8d,0x35,0x50,0x14,0x00,0x00,0x48,0x89,0xdf,0xe8,0x66,0xf5,0xff,0xff,0x41,0xbf,
    0x01,0x00,0x00,0x00,0xe9,0x50,0x04,0x00,0x00]⟩

theorem body1b4cFound : body1b4c.found image := sectionAt (by decide +kernel)

def body1c35 : Region := ⟨0x1c35,
   [0x45,0x31,0xff,0x48,0x8d,0x75,0xd0,0xbf,0x1b,0x00,0x00,0x00,0x31,0xd2,0xe8,0x08,
    0x06,0x00,0x00,0x48,0x85,0xc0,0x0f,0x88,0xcc,0x02,0x00,0x00,0xb8,0x16,0x00,0x00,
    0x00,0x0f,0x05,0x48,0x85,0xc0,0x0f,0x84,0x39,0x04,0x00,0x00,0x49,0x89,0xc6,0x48,
    0x63,0x7d,0xd4,0xb8,0x05,0x00,0x00,0x00,0x0f,0x05,0x4d,0x85,0xf6,0x0f,0x88,0x71,
    0x03,0x00,0x00,0x31,0xdb,0x4c,0x8d,0x3d,0xcf,0xe6,0x03,0x00,0x4c,0x8d,0x65,0x80,
    0xeb,0x32,0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00,0x8b,0x45,0xd0,0x89,0x45,
    0x80,0xc7,0x45,0x84,0x01,0x00,0x00,0x00,0xbe,0x01,0x00,0x00,0x00,0xb8,0x1e,0x00,
    0x00,0x00,0x4c,0x89,0xe7,0x48,0xc7,0xc2,0xff,0xff,0xff,0xff,0x0f,0x05,0x31,0xc0,
    0x84,0xc0,0x75,0x4c,0x48,0x63,0x7d,0xd0,0xba,0x00,0x20,0x00,0x00,0x4c,0x89,0xfe,
    0x31,0xc0,0x0f,0x05,0x48,0x83,0xf8,0xf5,0x74,0xc1,0x48,0x85,0xc0,0x7e,0x2b,0x41,
    0xbd,0x80,0x3f,0x00,0x00,0x49,0x29,0xdd,0x4c,0x39,0xe8,0x4c,0x0f,0x42,0xe8,0x48,
    0x8d,0x05,0x65,0x06,0x04,0x00,0x48,0x8d,0x3c,0x18,0x4c,0x89,0xfe,0x4c,0x89,0xea,
    0xe8,0xf6,0xf1,0xff,0xff,0x4c,0x01,0xeb,0xeb,0xb4,0xb0,0x01,0x84,0xc0,0x74,0xb4,
    0x48,0x63,0x7d,0xd0,0xb8,0x05,0x00,0x00,0x00,0x0f,0x05,0xc7,0x45,0x80,0x00,0x00,
    0x00,0x00,0x48,0x8d,0x75,0x80,0x0f,0x1f,0x44,0x00,0x00,0xb8,0x18,0x00,0x00,0x00,
    0x4c,0x89,0xf7,0x31,0xd2,0x45,0x31,0xd2,0x0f,0x05,0x48,0x83,0xf8,0xf5,0x74,0xeb,
    0x4c,0x39,0xf0,0x0f,0x85,0xc2,0x02,0x00,0x00,0x4c,0x8d,0x3d,0xbb,0xa2,0x00,0x00,
    0x48,0x8d,0x35,0x55,0x13,0x00,0x00,0x4c,0x89,0xff,0xe8,0x3c,0xf4,0xff,0xff,0x4c,
    0x89,0xff,0x4c,0x89,0xf6,0xe8,0xd1,0xf5,0xff,0xff,0xf6,0x45,0x80,0x7f,0x0f,0x84,
    0xb3,0x02,0x00,0x00,0x48,0x8d,0x3d,0x90,0xa2,0x00,0x00,0x48,0x8d,0x35,0xce,0x12,
    0x00,0x00,0xe8,0x14,0xf4,0xff,0xff,0x8b,0x45,0x80,0x83,0xe0,0x7f,0xe9,0xac,0x02,
    0x00,0x00]⟩

theorem body1c35Found : body1c35.found image := sectionAt (by decide +kernel)

def body1d87 : Region := ⟨0x1d87,
   [0x48,0x8d,0x3d,0x42,0xa3,0x02,0x00,0x45,0x31,0xff,0xb8,0x04,0x00,0x00,0x00,0x31,
    0xf6,0x31,0xd2,0x0f,0x05,0x49,0x89,0xc6,0x48,0x85,0xc0,0x0f,0x88,0x1a,0x01,0x00,
    0x00,0x45,0x31,0xc0,0x4c,0x8d,0x25,0x9e,0xe5,0x03,0x00,0xeb,0x46,0x66,0x66,0x66,
    0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00,0xb8,0x05,0x00,0x00,0x00,0x4c,0x89,
    0xf7,0x0f,0x05,0x48,0x8d,0x3d,0x2f,0xa2,0x00,0x00,0x4c,0x89,0xc3,0xe8,0x37,0xf2,
    0xff,0xff,0x48,0x8d,0x3d,0xec,0x12,0x00,0x00,0x4c,0x89,0xee,0xe8,0x88,0x04,0x00,
    0x00,0x49,0x89,0xd8,0x41,0xbf,0x01,0x00,0x00,0x00,0x45,0x85,0xff,0x0f,0x85,0xdc,
    0x00,0x00,0x00,0xba,0x00,0x20,0x00,0x00,0x4c,0x89,0xf7,0x4c,0x89,0xe6,0x31,0xc0,
    0x0f,0x05,0x49,0x89,0xc5,0x48,0x85,0xc0,0x78,0xaf,0x41,0xbf,0x02,0x00,0x00,0x00,
    0x74,0xd8,0x4c,0x89,0xe3,0x4d,0x89,0xec,0x4d,0x01,0xc4,0x49,0x81,0xfc,0xc1,0x3f,
    0x00,0x00,0x7c,0x34,0xba,0xc0,0x3f,0x00,0x00,0x4c,0x29,0xc2,0x4c,0x8d,0x2d,0xc6,
    0xa1,0x00,0x00,0x4c,0x89,0xef,0x49,0x89,0xdc,0x48,0x89,0xde,0x4c,0x89,0xc3,0xe8,
    0xe5,0xf2,0xff,0xff,0x4c,0x89,0xef,0x48,0x8d,0x35,0x4d,0x14,0x00,0x00,0xe8,0x36,
    0xf3,0xff,0xff,0x49,0x89,0xd8,0xeb,0x92,0x48,0x8d,0x3d,0x9a,0xa1,0x00,0x00,0x48,
    0x89,0xde,0x4c,0x89,0xea,0xe8,0xbf,0xf2,0xff,0xff,0x45,0x31,0xff,0x4d,0x89,0xe0,
    0x49,0x89,0xdc,0xe9,0x72,0xff,0xff,0xff]⟩

theorem body1d87Found : body1d87.found image := sectionAt (by decide +kernel)

def body1e7f : Region := ⟨0x1e7f,
   [0x48,0x8d,0x3d,0x8a,0xe3,0x02,0x00,0xe8,0xe5,0xf0,0xff,0xff,0x48,0x8d,0x48,0xfb,
    0x48,0x83,0xf9,0xfc,0x72,0x1a,0x0f,0xb6,0x0d,0x74,0xe3,0x02,0x00,0x48,0x83,0xf8,
    0x04,0x0f,0x85,0xa6,0x00,0x00,0x00,0x80,0xf9,0x30,0x0f,0x84,0x9d,0x00,0x00,0x00,
    0x48,0x8d,0x3d,0x4a,0xa1,0x00,0x00,0x48,0x8d,0x35,0x45,0x13,0x00,0x00,0xe9,0xe7,
    0xfa,0xff,0xff,0x48,0x8d,0x3d,0xa4,0x11,0x00,0x00,0x4c,0x89,0xf6,0xe8,0x9f,0x03,
    0x00,0x00,0xe9,0xaf,0x01,0x00,0x00,0x41,0x83,0xff,0x02,0x0f,0x85,0xa2,0x01,0x00,
    0x00,0xb8,0x05,0x00,0x00,0x00,0x4c,0x89,0xf7,0x0f,0x05,0x41,0xbf,0x01,0x00,0x00,
    0x00,0x4d,0x85,0xc0,0x0f,0x85,0x8c,0x01,0x00,0x00,0x48,0x8d,0x3d,0x00,0xa1,0x00,
    0x00,0x48,0x8d,0x35,0xf9,0x13,0x00,0x00,0xe8,0x84,0xf2,0xff,0xff,0xe9,0x74,0x01,
    0x00,0x00,0x48,0x8d,0x3d,0x85,0x13,0x00,0x00,0xe9,0x5d,0x01,0x00,0x00,0x48,0x8d,
    0x3d,0x77,0x11,0x00,0x00,0x48,0x89,0xc6,0xe8,0x44,0x03,0x00,0x00,0xe9,0x54,0x01,
    0x00,0x00,0x48,0x8d,0x3d,0x35,0x11,0x00,0x00,0x48,0x89,0xde,0xe9,0x3d,0x01,0x00,
    0x00,0x48,0x8d,0x3d,0x42,0x11,0x00,0x00,0xe9,0x2e,0x01,0x00,0x00,0x31,0xd2,0x84,
    0xc9,0x74,0x34,0x48,0x8d,0x05,0xb8,0xe2,0x02,0x00,0x0f,0x1f,0x80,0x00,0x00,0x00,
    0x00,0x8d,0x71,0xc8,0x40,0x80,0xfe,0xf7,0x0f,0x86,0x9c,0x00,0x00,0x00,0x80,0xc1,
    0xd0,0x0f,0xb6,0xc9,0x8d,0x14,0xd1,0x0f,0xb6,0x08,0x48,0xff,0xc0,0x84,0xc9,0x75,
    0xe0,0x81,0xe2,0xff,0x01,0x00,0x00,0x48,0x8d,0x35,0x43,0xa1,0x02,0x00,0xbf,0x0a,
    0x00,0x00,0x00,0xe8,0xb9,0x02,0x00,0x00,0x48,0x85,0xc0,0x0f,0x88,0xd3,0x00,0x00,
    0x00,0x48,0x8d,0x1d,0x59,0xa0,0x00,0x00,0x48,0x8d,0x35,0x04,0x11,0x00,0x00,0x48,
    0x89,0xdf,0xe8,0xda,0xf1,0xff,0xff,0x48,0x8d,0x35,0x13,0xa1,0x02,0x00,0x48,0x89,
    0xdf,0xe8,0xcb,0xf1,0xff,0xff,0x48,0x8d,0x35,0x6f,0x10,0x00,0x00,0x48,0x89,0xdf,
    0xe8,0xbc,0xf1,0xff,0xff,0x48,0x8d,0x35,0x35,0xe2,0x02,0x00,0xe9,0x42,0xfc,0xff,
    0xff,0x48,0x8d,0x3d,0xa9,0x10,0x00,0x00,0xeb,0x12,0x48,0x63,0x7d,0xd0,0xb8,0x05,
    0x00,0x00,0x00,0x0f,0x05,0x48,0x8d,0x3d,0xe8,0x12,0x00,0x00,0x4c,0x89,0xf6,0xeb,
    0x7d]⟩

theorem body1e7fFound : body1e7f.found image := sectionAt (by decide +kernel)

def body2000 : Region := ⟨0x2000,
   [0x48,0x8d,0x3d,0x98,0x11,0x00,0x00,0xeb,0x71,0x48,0x8d,0x3d,0xf0,0x9f,0x00,0x00,
    0x48,0x8d,0x35,0x52,0x11,0x00,0x00,0xe9,0x8d,0xf9,0xff,0xff,0x48,0x8d,0x3d,0xdd,
    0x9f,0x00,0x00,0x48,0x8d,0x35,0x5e,0x12,0x00,0x00,0xe8,0x61,0xf1,0xff,0xff,0x0f,
    0xb6,0x45,0x81,0x89,0xc6,0x4c,0x8d,0x35,0xc4,0x9f,0x00,0x00,0x4c,0x89,0xf7,0xe8,
    0xec,0xf2,0xff,0xff,0x48,0x8d,0x35,0x31,0x11,0x00,0x00,0x4c,0x89,0xf7,0xe8,0x3d,
    0xf1,0xff,0xff,0x48,0x8d,0x35,0xf6,0x02,0x04,0x00,0x4c,0x89,0xf7,0x48,0x89,0xda,
    0xe8,0xcb,0xf0,0xff,0xff,0x45,0x31,0xff,0x66,0x83,0x7d,0x80,0x00,0x41,0x0f,0x94,
    0xc7,0xeb,0x12,0x48,0x8d,0x3d,0x86,0x0f,0x00,0x00,0x48,0x89,0xc6,0xe8,0xee,0x01,
    0x00,0x00,0x45,0x31,0xff,0x44,0x89,0xf8,0x48,0x81,0xc4,0x98,0x00,0x00,0x00,0x5b,
    0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem body2000Found : body2000.found image := sectionAt (by decide +kernel)

def body209a : Region := ⟨0x209a,
   [0x48,0x63,0x7d,0xd0,0xb8,0x05,0x00,0x00,0x00,0x0f,0x05,0x48,0x63,0x75,0xd4,0xbf,
    0x1c,0x00,0x00,0x00,0xba,0x01,0x00,0x00,0x00,0xe8,0x98,0x01,0x00,0x00,0x48,0x85,
    0xc0,0x78,0x18,0x48,0x63,0x75,0xd4,0xbf,0x1c,0x00,0x00,0x00,0xba,0x02,0x00,0x00,
    0x00,0xe8,0x80,0x01,0x00,0x00,0x48,0x85,0xc0,0x79,0x0e,0xbf,0x7e,0x00,0x00,0x00,
    0xb8,0x19,0x00,0x00,0x00,0x0f,0x05,0x0f,0x0b,0x8b,0x7d,0xd4,0x83,0xff,0x03,0x7c,
    0x07,0xb8,0x05,0x00,0x00,0x00,0x0f,0x05,0x48,0x8b,0x05,0xb7,0x9f,0x00,0x00,0x48,
    0x89,0x85,0x50,0xff,0xff,0xff,0x48,0x8b,0x05,0xa1,0x9f,0x00,0x00,0x48,0x89,0x85,
    0x48,0xff,0xff,0xff,0x48,0x8b,0x05,0x8b,0x9f,0x00,0x00,0x48,0x89,0x85,0x40,0xff,
    0xff,0xff,0x48,0xc7,0x85,0x78,0xff,0xff,0xff,0x00,0x00,0x00,0x00,0x48,0x8d,0x3d,
    0x51,0x10,0x00,0x00,0x48,0x8d,0xb5,0x40,0xff,0xff,0xff,0x48,0x8d,0x95,0x78,0xff,
    0xff,0xff,0xb8,0x17,0x00,0x00,0x00,0x0f,0x05,0x48,0x89,0xc3,0x48,0x8d,0x45,0x80,
    0x48,0x89,0x85,0x58,0xff,0xff,0xff,0x48,0xc7,0x85,0x60,0xff,0xff,0xff,0x00,0x00,
    0x00,0x00,0x48,0xc7,0x85,0x68,0xff,0xff,0xff,0x40,0x00,0x00,0x00,0xc7,0x85,0x70,
    0xff,0xff,0xff,0x00,0x00,0x00,0x00,0x48,0x8d,0x35,0x3b,0x11,0x00,0x00,0x4c,0x8d,
    0xb5,0x58,0xff,0xff,0xff,0x4c,0x89,0xf7,0xe8,0x09,0xf0,0xff,0xff,0x4c,0x89,0xf7,
    0x48,0x89,0xde,0xe8,0x9e,0xf1,0xff,0xff,0x4c,0x89,0xf7,0xbe,0x0a,0x00,0x00,0x00,
    0xe8,0x71,0xf0,0xff,0xff,0x48,0x8b,0xb5,0x58,0xff,0xff,0xff,0x48,0x8b,0x95,0x60,
    0xff,0xff,0xff,0xbf,0x01,0x00,0x00,0x00,0xe8,0x79,0xee,0xff,0xff,0xbf,0x7f,0x00,
    0x00,0x00,0xb8,0x19,0x00,0x00,0x00,0x0f,0x05,0x0f,0x0b]⟩

theorem body209aFound : body209a.found image := sectionAt (by decide +kernel)

theorem trapInventory :
    scanTraps installer.bytes 0x1750 = [] ∧
    scanTraps installCode.bytes 0x21d0 = [0x21f0,0x2219] ∧
    scanTraps fullCode.bytes 0x1030 = [0x1072,0x10a4] ∧
    scanTraps wrapperCode.bytes 0x2250 = [0x225d] ∧
    scanTraps body18a0.bytes 0x18a0 = [0x1929,0x1954] ∧
    scanTraps body19ce.bytes 0x19ce = [0x1a42,0x1a8a,0x1b17] ∧
    scanTraps body1b4c.bytes 0x1b4c = [] ∧
    scanTraps body1c35.bytes 0x1c35 = [0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d] ∧
    scanTraps body1d87.bytes 0x1d87 = [0x1d9a,0x1dc8,0x1e07] ∧
    scanTraps body1e7f.bytes 0x1e7f = [0x1ee8,0x1ff2] ∧
    scanTraps body2000.bytes 0x2000 = [] ∧
    scanTraps body209a.bytes 0x209a = [0x20a3,0x20df,0x20f0,0x2141,0x21c1] := by decide +kernel

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

section
omit [Bindings]

def digitLoop : Bytes → Nat → Option Nat
  | [], acc => some (acc % 512)
  | d :: ds, acc =>
    if 48 ≤ d && d ≤ 55 then digitLoop ds (acc*8 + (d.toNat-48)) else none

def checkedMode (b : Bytes) : Option Nat :=
  if b.isEmpty || b.length > 4 || (b.length == 4 && b.head? != some 48)
  then none else digitLoop b 0

theorem digitLoop_exact (b : Bytes) (a : Nat) :
    digitLoop b a = if b.all (fun d => 48 ≤ d && d ≤ 55) then
      some ((b.foldl (fun n d => 8*n + (d.toNat-48)) a) % 512) else none := by
  induction b generalizing a with
  | nil => rfl
  | cons d ds ih =>
    simp only [digitLoop,List.all_cons,List.foldl_cons,ih,Nat.mul_comm a 8]
    by_cases h : 48 ≤ d ∧ d ≤ 55 <;> simp [h]

theorem checkedMode_exact (b : Bytes) : checkedMode b = Harness.Workspace.mode b := by
  unfold checkedMode Harness.Workspace.mode
  rw [digitLoop_exact]

def browseLoop (op : Harness.Workspace.Op) (c : Choices) : List Attempt :=
  List.replicate c.reads ⟨op,true⟩ ++
    (if c.success then [] else [⟨op,false⟩]) ++ [⟨.close 2,c.closed⟩]

def browseCalls (p : Harness.Workspace.Name) (op : Harness.Workspace.Op) (c : Choices) : List Attempt :=
  ⟨.openFile 2 p {} 0,c.opened⟩ :: (if c.opened then browseLoop op c else [])

def directCalls (a : Action) (c : Choices) : List Attempt :=
  let p := Harness.Workspace.work a.first
  match a.tool with
  | .listDir => browseCalls p (.listDir 2) c
  | .readFile => browseCalls p (.read 2 8192) c
  | .writeFile => replacement p 420 a.value c
  | .stat => [⟨.stat p,c.success⟩]
  | .chmod => match checkedMode a.value with
    | none => []
    | some m => [⟨.chmod p m,c.success⟩]
  | .rename => match a.second with
    | none => []
    | some q => [⟨.rename p (Harness.Workspace.work q),c.success⟩]
  | .run =>
    if c.pipe then
      let start : Attempt := ⟨.fork 0,c.forked⟩
      if c.forked then
        if c.wired then [start,⟨.exec [literal "work",literal "bin",literal "tinycc"]
            [literal "tinycc",a.first.bytes],c.executed⟩] else [start]
      else [start]
    else []

theorem directCalls_exact (a : Action) (c : Choices) : directCalls a c = Harness.Workspace.invoke a c := by
  unfold directCalls Harness.Workspace.invoke
  simp only [checkedMode_exact,replacement_exact]
  cases a.tool with
  | chmod => cases Harness.Workspace.mode a.value <;> rfl
  | rename => cases a.second <;> rfl
  | run => cases c.pipe <;> cases c.forked <;> cases c.wired <;> rfl
  | _ => rfl

end

structure Resources where
  fd : Word
  pid : Word
  rd : BitVec 32
  wr : BitVec 32

def Resources.Fresh (q : Resources) : Prop :=
  2 ≤ q.fd.toNat ∧ 2 ≤ q.rd.toNat ∧ 2 ≤ q.wr.toNat ∧
  q.rd ≠ q.wr ∧ q.rd.signExtend 64 = q.rd.setWidth 64 ∧
    q.wr.signExtend 64 = q.wr.setWidth 64

def PinnedPath (p : Word) : Prop :=
  ∃ e ∈ manifest, p = pcAt e.addr

def Sink (q : Resources) (fd : Word) : Prop := fd = q.fd ∨ fd = 1

inductive PairArgs (q : Resources) (nr a b : Word) : Prop where
  | mkdir : nr = 12 → a = 0x10002c0d0 → b = 493 → PairArgs q nr a b
  | stat : nr = 8 → a = 0x10002c0d0 → PairArgs q nr a b
  | rename : nr = 15 → a = 0x10002c0d0 → b = 0x100040220 → PairArgs q nr a b
  | pipe : nr = 27 → b = 0 → PairArgs q nr a b
  | chmod : nr = 10 → a = 0x10002c0d0 → b.toNat ≤ 511 → PairArgs q nr a b
  | install : nr = 10 → PinnedPath a → PairArgs q nr a b
  | dup : nr = 28 → a = q.wr.signExtend 64 → (b = 1 ∨ b = 2) → PairArgs q nr a b

omit [Bindings] in
private theorem maskBound (v : BitVec 32) : ((v &&& 511).setWidth 64).toNat ≤ 511 := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_and]
  have hb : v.toNat &&& 511 ≤ 511 := Nat.and_le_right
  change (v.toNat &&& 511) % 2^64 ≤ 511
  omega

def indexOfPc (x : Word) : Nat := x.toNat % 2^32

omit [Bindings] in
private theorem decodePc (i : Nat) (hi : i < 0x2324) : indexOfPc (pcAt i) = i := by
  change (0x100000000 + i % 2^64) % 2^64 % 2^32 = i
  omega

def Slots (q : Resources) (i : Nat) (s : X86.State σ) : Prop :=
  if i < 0x1fe9 then
    if i < 0x1cb9 then
      if i < 0x1c64 then
        if i = 0x1858 then (PinnedPath (memLoad s.external (gpr s 5 + (-0x38#64)) 64)) else True
      else if i = 0x1c64 then ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr) else True
    else if i < 0x1d05 then
      if i = 0x1cb9 then ((memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd) else True
    else if i = 0x1d05 then ((memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd) else True
  else if i < 0x20a5 then
    if i < 0x209a then
      if i = 0x1fe9 then ((memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd) else True
    else if i = 0x209a then ((memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd) else True
  else if i < 0x20bd then
    if i = 0x20a5 then ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr) else True
  else if i < 0x20e3 then
    if i = 0x20bd then ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr) else True
  else if i = 0x20e3 then ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr) else True

def Facts (q : Resources) (i : Nat) (s : X86.State σ) : Prop :=
  if i < 0x1ca2 then
    if i < 0x1944 then
      if i < 0x10da then
        if i < 0x107a then
          if i < 0x104c then
            if i < 0x103f then
              if i < 0x1039 then
                if i < 0x1033 then
                  if i = 0x1030 then (Sink q (gpr s 7)) else True
                else if i = 0x1033 then (Sink q (gpr s 7)) else True
              else if i < 0x103a then
                if i = 0x1039 then (Sink q (gpr s 7)) else True
              else if i < 0x103d then
                if i = 0x103a then (Sink q (gpr s 7)) else True
              else if i = 0x103d then (Sink q (gpr s 7)) else True
            else if i < 0x1043 then
              if i < 0x1041 then
                if i = 0x103f then (Sink q (gpr s 7)) else True
              else if i < 0x1042 then
                if i = 0x1041 then (Sink q (gpr s 7)) else True
              else if i = 0x1042 then (Sink q (gpr s 7)) else True
            else if i < 0x1046 then
              if i = 0x1043 then (Sink q (gpr s 7)) else True
            else if i < 0x1049 then
              if i = 0x1046 then (Sink q (gpr s 7)) else True
            else if i = 0x1049 then (Sink q (gpr s 7)) else True
          else if i < 0x1067 then
            if i < 0x1053 then
              if i < 0x104f then
                if i = 0x104c then (Sink q (gpr s 3)) else True
              else if i = 0x104f then (Sink q (gpr s 3)) else True
            else if i < 0x1060 then
              if i = 0x1053 then (Sink q (gpr s 3)) else True
            else if i < 0x1064 then
              if i = 0x1060 then (Sink q (gpr s 3)) else True
            else if i = 0x1064 then (Sink q (gpr s 3)) else True
          else if i < 0x1072 then
            if i < 0x106a then
              if i = 0x1067 then (Sink q (gpr s 3)) else True
            else if i < 0x106f then
              if i = 0x106a then (Sink q (gpr s 3)) else True
            else if i = 0x106f then ((gpr s 0) = 1 ∧ Sink q (gpr s 3)) else True
          else if i < 0x1074 then
            if i = 0x1072 then ((gpr s 0) = 1 ∧ Sink q (gpr s 7) ∧ Sink q (gpr s 3)) else True
          else if i < 0x1078 then
            if i = 0x1074 then (Sink q (gpr s 3)) else True
          else if i = 0x1078 then (Sink q (gpr s 3)) else True
        else if i < 0x10af then
          if i < 0x109a then
            if i < 0x1084 then
              if i < 0x107d then
                if i = 0x107a then (Sink q (gpr s 3)) else True
              else if i = 0x107d then (Sink q (gpr s 3)) else True
            else if i < 0x1090 then
              if i = 0x1084 then (Sink q (gpr s 3)) else True
            else if i < 0x1095 then
              if i = 0x1090 then (Sink q (gpr s 3)) else True
            else if i = 0x1095 then ((gpr s 6) = 1 ∧ Sink q (gpr s 3)) else True
          else if i < 0x10a6 then
            if i < 0x109d then
              if i = 0x109a then ((gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ Sink q (gpr s 3)) else True
            else if i < 0x10a4 then
              if i = 0x109d then ((gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ Sink q (gpr s 3)) else True
            else if i = 0x10a4 then ((gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 2) = (-1) ∧ Sink q (gpr s 3)) else True
          else if i < 0x10aa then
            if i = 0x10a6 then (Sink q (gpr s 3)) else True
          else if i < 0x10ac then
            if i = 0x10aa then (Sink q (gpr s 3)) else True
          else if i = 0x10ac then (Sink q (gpr s 3)) else True
        else if i < 0x10c0 then
          if i < 0x10b5 then
            if i < 0x10b1 then
              if i = 0x10af then (Sink q (gpr s 3)) else True
            else if i = 0x10b1 then (Sink q (gpr s 3)) else True
          else if i < 0x10b9 then
            if i = 0x10b5 then (Sink q (gpr s 3)) else True
          else if i < 0x10be then
            if i = 0x10b9 then (Sink q (gpr s 3)) else True
          else if i = 0x10be then (Sink q (gpr s 3)) else True
        else if i < 0x10d0 then
          if i < 0x10c3 then
            if i = 0x10c0 then (Sink q (gpr s 3)) else True
          else if i < 0x10c7 then
            if i = 0x10c3 then (Sink q (gpr s 3)) else True
          else if i = 0x10c7 then (Sink q (gpr s 3)) else True
        else if i < 0x10d5 then
          if i = 0x10d0 then (Sink q (gpr s 3)) else True
        else if i < 0x10d8 then
          if i = 0x10d5 then (Sink q (gpr s 3)) else True
        else if i = 0x10d8 then (Sink q (gpr s 3)) else True
      else if i < 0x17fc then
        if i < 0x10fe then
          if i < 0x10e8 then
            if i < 0x10df then
              if i < 0x10dc then
                if i = 0x10da then (Sink q (gpr s 3)) else True
              else if i = 0x10dc then (Sink q (gpr s 3)) else True
            else if i < 0x10e1 then
              if i = 0x10df then (Sink q (gpr s 3)) else True
            else if i < 0x10e4 then
              if i = 0x10e1 then (Sink q (gpr s 3)) else True
            else if i = 0x10e4 then (Sink q (gpr s 3)) else True
          else if i < 0x10f2 then
            if i < 0x10eb then
              if i = 0x10e8 then (Sink q (gpr s 3)) else True
            else if i < 0x10ee then
              if i = 0x10eb then (Sink q (gpr s 3)) else True
            else if i = 0x10ee then (Sink q (gpr s 3)) else True
          else if i < 0x10f9 then
            if i = 0x10f2 then (Sink q (gpr s 3)) else True
          else if i < 0x10fc then
            if i = 0x10f9 then (Sink q (gpr s 3)) else True
          else if i = 0x10fc then (Sink q (gpr s 3)) else True
        else if i < 0x17e5 then
          if i < 0x1103 then
            if i < 0x1100 then
              if i = 0x10fe then (Sink q (gpr s 3)) else True
            else if i = 0x1100 then (Sink q (gpr s 3)) else True
          else if i < 0x17de then
            if i = 0x1103 then (Sink q (gpr s 3)) else True
          else if i < 0x17e1 then
            if i = 0x17de then ((gpr s 12) = 0x10002c0d0) else True
          else if i = 0x17e1 then ((gpr s 12) = 0x10002c0d0) else True
        else if i < 0x17f1 then
          if i < 0x17e8 then
            if i = 0x17e5 then ((gpr s 12) = 0x10002c0d0) else True
          else if i < 0x17ed then
            if i = 0x17e8 then ((gpr s 12) = 0x10002c0d0) else True
          else if i = 0x17ed then ((gpr s 12) = 0x10002c0d0) else True
        else if i < 0x17f3 then
          if i = 0x17f1 then ((gpr s 12) = 0x10002c0d0) else True
        else if i < 0x17f6 then
          if i = 0x17f3 then ((gpr s 12) = 0x10002c0d0) else True
        else if i = 0x17f6 then ((gpr s 6) = 0x10002c0d0) else True
      else if i < 0x185c then
        if i < 0x1814 then
          if i < 0x180c then
            if i < 0x1807 then
              if i = 0x17fc then ((gpr s 6) = 0x10002c0d0) else True
            else if i = 0x1807 then ((gpr s 6) = 0x10002c0d0) else True
          else if i < 0x180f then
            if i = 0x180c then ((gpr s 6) = 0x10002c0d0) else True
          else if i < 0x1812 then
            if i = 0x180f then ((gpr s 6) = 0x10002c0d0) else True
          else if i = 0x1812 then ((gpr s 6) = 0x10002c0d0) else True
        else if i < 0x1820 then
          if i < 0x1819 then
            if i = 0x1814 then ((gpr s 6) = 0x10002c0d0) else True
          else if i < 0x181b then
            if i = 0x1819 then ((gpr s 6) = 0x10002c0d0) else True
          else if i = 0x181b then ((gpr s 6) = 0x10002c0d0) else True
        else if i < 0x1825 then
          if i = 0x1820 then ((gpr s 6) = 0x10002c0d0) else True
        else if i < 0x182a then
          if i = 0x1825 then ((gpr s 7) = 12 ∧ (gpr s 6) = 0x10002c0d0) else True
        else if i = 0x182a then ((gpr s 7) = 12 ∧ (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2) = 493) else True
      else if i < 0x192b then
        if i < 0x191f then
          if i < 0x191a then
            if i = 0x185c then (PinnedPath (gpr s 7)) else True
          else if i = 0x191a then ((gpr s 7) = 0x10002c0d0) else True
        else if i < 0x1924 then
          if i = 0x191f then ((gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241) else True
        else if i < 0x1929 then
          if i = 0x1924 then ((gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241 ∧ (gpr s 2) = 420) else True
        else if i = 0x1929 then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241 ∧ (gpr s 2) = 420) else True
      else if i < 0x1937 then
        if i < 0x192e then
          if i = 0x192b then ((gpr s 0) = q.fd) else True
        else if i < 0x1931 then
          if i = 0x192e then ((gpr s 3) = q.fd) else True
        else if i = 0x1931 then ((gpr s 3) = q.fd) else True
      else if i < 0x193e then
        if i = 0x1937 then ((gpr s 3) = q.fd) else True
      else if i < 0x1941 then
        if i = 0x193e then ((gpr s 3) = q.fd ∧ (gpr s 6) = 0x100030210) else True
      else if i = 0x1941 then ((gpr s 7) = q.fd ∧ (gpr s 6) = 0x100030210 ∧ (gpr s 3) = q.fd) else True
    else if i < 0x1abb then
      if i < 0x1a70 then
        if i < 0x1a40 then
          if i < 0x19d5 then
            if i < 0x194c then
              if i < 0x1949 then
                if i = 0x1944 then ((gpr s 7) = q.fd ∧ (gpr s 6) = 0x100030210 ∧ (gpr s 3) = q.fd) else True
              else if i = 0x1949 then ((gpr s 3) = q.fd) else True
            else if i < 0x1951 then
              if i = 0x194c then ((gpr s 3) = q.fd) else True
            else if i < 0x1954 then
              if i = 0x1951 then ((gpr s 0) = 5 ∧ (gpr s 3) = q.fd) else True
            else if i = 0x1954 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.fd) else True
          else if i < 0x1a36 then
            if i < 0x19dc then
              if i = 0x19d5 then ((gpr s 6) = 0x10002c0d0) else True
            else if i < 0x19e1 then
              if i = 0x19dc then ((gpr s 6) = 0x10002c0d0 ∧ (gpr s 2) = 0x100040220) else True
            else if i = 0x19e1 then ((gpr s 7) = 15 ∧ (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2) = 0x100040220) else True
          else if i < 0x1a39 then
            if i = 0x1a36 then ((gpr s 7) = 0x10002c0d0) else True
          else if i < 0x1a3e then
            if i = 0x1a39 then ((gpr s 7) = 0x10002c0d0) else True
          else if i = 0x1a3e then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0) else True
        else if i < 0x1a50 then
          if i < 0x1a44 then
            if i < 0x1a42 then
              if i = 0x1a40 then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0) else True
            else if i = 0x1a42 then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 ∧ (gpr s 2) = 0) else True
          else if i < 0x1a47 then
            if i = 0x1a44 then ((gpr s 0) = q.fd) else True
          else if i < 0x1a4a then
            if i = 0x1a47 then ((gpr s 14) = q.fd) else True
          else if i = 0x1a4a then ((gpr s 14) = q.fd) else True
        else if i < 0x1a60 then
          if i < 0x1a55 then
            if i = 0x1a50 then ((gpr s 14) = q.fd) else True
          else if i < 0x1a59 then
            if i = 0x1a55 then ((gpr s 14) = q.fd) else True
          else if i = 0x1a59 then ((gpr s 14) = q.fd) else True
        else if i < 0x1a67 then
          if i = 0x1a60 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1a69 then
          if i = 0x1a67 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1a69 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1a94 then
        if i < 0x1a84 then
          if i < 0x1a74 then
            if i < 0x1a72 then
              if i = 0x1a70 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
            else if i = 0x1a72 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i < 0x1a7a then
            if i = 0x1a74 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i < 0x1a7f then
            if i = 0x1a7a then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i = 0x1a7f then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192) else True
        else if i < 0x1a8c then
          if i < 0x1a87 then
            if i = 0x1a84 then ((gpr s 0) = 11 ∧ (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192) else True
          else if i < 0x1a8a then
            if i = 0x1a87 then ((gpr s 0) = 11 ∧ (gpr s 7) = q.fd ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd) else True
          else if i = 0x1a8a then ((gpr s 0) = 11 ∧ (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1a8f then
          if i = 0x1a8c then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1a92 then
          if i = 0x1a8f then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1a92 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1aa3 then
        if i < 0x1a98 then
          if i < 0x1a96 then
            if i = 0x1a94 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i = 0x1a96 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1a9a then
          if i = 0x1a98 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1aa0 then
          if i = 0x1a9a then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1aa0 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1ab3 then
        if i < 0x1aa8 then
          if i = 0x1aa3 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1aad then
          if i = 0x1aa8 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1aad then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1ab6 then
        if i = 0x1ab3 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1ab9 then
        if i = 0x1ab6 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i = 0x1ab9 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
    else if i < 0x1b53 then
      if i < 0x1af0 then
        if i < 0x1ad1 then
          if i < 0x1ac3 then
            if i < 0x1abf then
              if i = 0x1abb then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
            else if i = 0x1abf then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i < 0x1ac6 then
            if i = 0x1ac3 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i < 0x1acb then
            if i = 0x1ac6 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i = 0x1acb then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1adb then
          if i < 0x1ad3 then
            if i = 0x1ad1 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i < 0x1ad6 then
            if i = 0x1ad3 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i = 0x1ad6 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1ae0 then
          if i = 0x1adb then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1ae2 then
          if i = 0x1ae0 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1ae2 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1b05 then
        if i < 0x1afa then
          if i < 0x1af7 then
            if i = 0x1af0 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
          else if i = 0x1af7 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1aff then
          if i = 0x1afa then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1b01 then
          if i = 0x1aff then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1b01 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1b0f then
        if i < 0x1b07 then
          if i = 0x1b05 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i < 0x1b09 then
          if i = 0x1b07 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
        else if i = 0x1b09 then ((gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350) else True
      else if i < 0x1b14 then
        if i = 0x1b0f then ((gpr s 14) = q.fd) else True
      else if i < 0x1b17 then
        if i = 0x1b14 then ((gpr s 0) = 5 ∧ (gpr s 14) = q.fd) else True
      else if i = 0x1b17 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.fd) else True
    else if i < 0x1c6d then
      if i < 0x1c56 then
        if i < 0x1b5c then
          if i < 0x1b57 then
            if i = 0x1b53 then ((gpr s 6) = 0x10002c0d0) else True
          else if i = 0x1b57 then ((gpr s 6) = 0x10002c0d0) else True
        else if i < 0x1c41 then
          if i = 0x1b5c then ((gpr s 7) = 8 ∧ (gpr s 6) = 0x10002c0d0) else True
        else if i < 0x1c43 then
          if i = 0x1c41 then ((gpr s 7) = 27) else True
        else if i = 0x1c43 then ((gpr s 7) = 27 ∧ (gpr s 2) = 0) else True
      else if i < 0x1c61 then
        if i < 0x1c58 then
          if i = 0x1c56 then ((gpr s 0) = 22) else True
        else if i < 0x1c5b then
          if i = 0x1c58 then ((gpr s 0) = q.pid) else True
        else if i = 0x1c5b then ((gpr s 0) = q.pid) else True
      else if i < 0x1c64 then
        if i = 0x1c61 then ((gpr s 0) = q.pid) else True
      else if i < 0x1c68 then
        if i = 0x1c64 then ((gpr s 14) = q.pid) else True
      else if i = 0x1c68 then ((gpr s 7) = q.wr.signExtend 64 ∧ (gpr s 14) = q.pid) else True
    else if i < 0x1c85 then
      if i < 0x1c78 then
        if i < 0x1c6f then
          if i = 0x1c6d then ((gpr s 0) = 5 ∧ (gpr s 7) = q.wr.signExtend 64 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1c72 then
          if i = 0x1c6f then ((gpr s 14) = q.pid) else True
        else if i = 0x1c72 then ((gpr s 14) = q.pid) else True
      else if i < 0x1c7a then
        if i = 0x1c78 then ((gpr s 14) = q.pid) else True
      else if i < 0x1c81 then
        if i = 0x1c7a then ((gpr s 14) = q.pid) else True
      else if i = 0x1c81 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
    else if i < 0x1c93 then
      if i < 0x1c87 then
        if i = 0x1c85 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
      else if i < 0x1c90 then
        if i = 0x1c87 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
      else if i = 0x1c90 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
    else if i < 0x1c96 then
      if i = 0x1c93 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
    else if i < 0x1c9d then
      if i = 0x1c96 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
    else if i = 0x1c9d then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
  else if i < 0x1e40 then
    if i < 0x1d91 then
      if i < 0x1cef then
        if i < 0x1cc7 then
          if i < 0x1cb5 then
            if i < 0x1caa then
              if i < 0x1ca7 then
                if i = 0x1ca2 then ((gpr s 6) = 1 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
              else if i = 0x1ca7 then ((gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i < 0x1cb1 then
              if i = 0x1caa then ((gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i < 0x1cb3 then
              if i = 0x1cb1 then ((gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 2) = (-1) ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i = 0x1cb3 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cbd then
            if i < 0x1cb7 then
              if i = 0x1cb5 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i < 0x1cb9 then
              if i = 0x1cb7 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i = 0x1cb9 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cc2 then
            if i = 0x1cbd then ((gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cc5 then
            if i = 0x1cc2 then ((gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.pid) else True
          else if i = 0x1cc5 then ((gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1cd4 then
          if i < 0x1ccd then
            if i < 0x1cc9 then
              if i = 0x1cc7 then ((gpr s 0) = 0 ∧ (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i = 0x1cc9 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1ccf then
            if i = 0x1ccd then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cd2 then
            if i = 0x1ccf then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i = 0x1cd2 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1ce0 then
          if i < 0x1cda then
            if i = 0x1cd4 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cdd then
            if i = 0x1cda then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i = 0x1cdd then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1ce4 then
          if i = 0x1ce0 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1ceb then
          if i = 0x1ce4 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i = 0x1ceb then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
      else if i < 0x1d10 then
        if i < 0x1cff then
          if i < 0x1cf5 then
            if i < 0x1cf2 then
              if i = 0x1cef then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
            else if i = 0x1cf2 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cfa then
            if i = 0x1cf5 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1cfd then
            if i = 0x1cfa then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i = 0x1cfd then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1d05 then
          if i < 0x1d01 then
            if i = 0x1cff then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i < 0x1d03 then
            if i = 0x1d01 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
          else if i = 0x1d03 then ((gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1d09 then
          if i = 0x1d05 then ((gpr s 14) = q.pid) else True
        else if i < 0x1d0e then
          if i = 0x1d09 then ((gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 14) = q.pid) else True
        else if i = 0x1d0e then ((gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 14) = q.pid) else True
      else if i < 0x1d28 then
        if i < 0x1d1b then
          if i < 0x1d17 then
            if i = 0x1d10 then ((gpr s 14) = q.pid) else True
          else if i = 0x1d17 then ((gpr s 14) = q.pid) else True
        else if i < 0x1d20 then
          if i = 0x1d1b then ((gpr s 14) = q.pid) else True
        else if i < 0x1d25 then
          if i = 0x1d20 then ((gpr s 14) = q.pid) else True
        else if i = 0x1d25 then ((gpr s 0) = 24 ∧ (gpr s 14) = q.pid) else True
      else if i < 0x1d2f then
        if i < 0x1d2a then
          if i = 0x1d28 then ((gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 14) = q.pid) else True
        else if i < 0x1d2d then
          if i = 0x1d2a then ((gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 2) = 0 ∧ (gpr s 14) = q.pid) else True
        else if i = 0x1d2d then ((gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 2) = 0 ∧ (gpr s 10) = 0 ∧ (gpr s 14) = q.pid) else True
      else if i < 0x1d33 then
        if i = 0x1d2f then ((gpr s 14) = q.pid) else True
      else if i < 0x1d8e then
        if i = 0x1d33 then ((gpr s 14) = q.pid) else True
      else if i = 0x1d8e then ((gpr s 7) = 0x10002c0d0) else True
    else if i < 0x1df1 then
      if i < 0x1dc0 then
        if i < 0x1d9f then
          if i < 0x1d98 then
            if i < 0x1d96 then
              if i = 0x1d91 then ((gpr s 7) = 0x10002c0d0) else True
            else if i = 0x1d96 then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0) else True
          else if i < 0x1d9a then
            if i = 0x1d98 then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0) else True
          else if i < 0x1d9c then
            if i = 0x1d9a then ((gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 ∧ (gpr s 2) = 0) else True
          else if i = 0x1d9c then ((gpr s 0) = q.fd) else True
        else if i < 0x1dab then
          if i < 0x1da2 then
            if i = 0x1d9f then ((gpr s 14) = q.fd) else True
          else if i < 0x1da8 then
            if i = 0x1da2 then ((gpr s 14) = q.fd) else True
          else if i = 0x1da8 then ((gpr s 14) = q.fd) else True
        else if i < 0x1db2 then
          if i = 0x1dab then ((gpr s 14) = q.fd) else True
        else if i < 0x1db4 then
          if i = 0x1db2 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i = 0x1db4 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1dd4 then
        if i < 0x1dc8 then
          if i < 0x1dc5 then
            if i = 0x1dc0 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i = 0x1dc5 then ((gpr s 0) = 5 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1dca then
          if i = 0x1dc8 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.fd ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1dd1 then
          if i = 0x1dca then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i = 0x1dd1 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1de3 then
        if i < 0x1dd9 then
          if i = 0x1dd4 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1de0 then
          if i = 0x1dd9 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i = 0x1de0 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1de8 then
        if i = 0x1de3 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1deb then
        if i = 0x1de8 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i = 0x1deb then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
    else if i < 0x1e17 then
      if i < 0x1e05 then
        if i < 0x1dfa then
          if i < 0x1df4 then
            if i = 0x1df1 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i = 0x1df4 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1dff then
          if i = 0x1dfa then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1e02 then
          if i = 0x1dff then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 ∧ (gpr s 2) = 8192) else True
        else if i = 0x1e02 then ((gpr s 7) = q.fd ∧ (gpr s 12) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd) else True
      else if i < 0x1e0c then
        if i < 0x1e07 then
          if i = 0x1e05 then ((gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1e09 then
          if i = 0x1e07 then ((gpr s 0) = 0 ∧ (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i = 0x1e09 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1e0f then
        if i = 0x1e0c then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1e11 then
        if i = 0x1e0f then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i = 0x1e11 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
    else if i < 0x1e29 then
      if i < 0x1e1c then
        if i < 0x1e19 then
          if i = 0x1e17 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i = 0x1e19 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1e1f then
        if i = 0x1e1c then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
      else if i < 0x1e22 then
        if i = 0x1e1f then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
      else if i = 0x1e22 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
    else if i < 0x1e33 then
      if i < 0x1e2b then
        if i = 0x1e29 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
      else if i < 0x1e30 then
        if i = 0x1e2b then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
      else if i = 0x1e30 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
    else if i < 0x1e3a then
      if i = 0x1e33 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
    else if i < 0x1e3d then
      if i = 0x1e3a then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
    else if i = 0x1e3d then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
  else if i < 0x213c then
    if i < 0x1f50 then
      if i < 0x1e6c then
        if i < 0x1e55 then
          if i < 0x1e46 then
            if i < 0x1e43 then
              if i = 0x1e40 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
            else if i = 0x1e43 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i < 0x1e4b then
            if i = 0x1e46 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i < 0x1e4e then
            if i = 0x1e4b then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i = 0x1e4e then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1e5f then
          if i < 0x1e5a then
            if i = 0x1e55 then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i < 0x1e5d then
            if i = 0x1e5a then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
          else if i = 0x1e5d then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
        else if i < 0x1e66 then
          if i = 0x1e5f then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
        else if i < 0x1e69 then
          if i = 0x1e66 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
        else if i = 0x1e69 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
      else if i < 0x1ed6 then
        if i < 0x1e74 then
          if i < 0x1e71 then
            if i = 0x1e6c then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
          else if i = 0x1e71 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
        else if i < 0x1e77 then
          if i = 0x1e74 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
        else if i < 0x1e7a then
          if i = 0x1e77 then ((gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350) else True
        else if i = 0x1e7a then ((gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350) else True
      else if i < 0x1ee5 then
        if i < 0x1eda then
          if i = 0x1ed6 then ((gpr s 14) = q.fd) else True
        else if i < 0x1ee0 then
          if i = 0x1eda then ((gpr s 14) = q.fd) else True
        else if i = 0x1ee0 then ((gpr s 14) = q.fd) else True
      else if i < 0x1ee8 then
        if i = 0x1ee5 then ((gpr s 0) = 5 ∧ (gpr s 14) = q.fd) else True
      else if i < 0x1f4e then
        if i = 0x1ee8 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.fd) else True
      else if i = 0x1f4e then ((gpr s 2).toNat ≤ 511) else True
    else if i < 0x20c1 then
      if i < 0x1ff2 then
        if i < 0x1f8d then
          if i < 0x1f86 then
            if i = 0x1f50 then ((gpr s 2).toNat ≤ 511) else True
          else if i = 0x1f86 then ((gpr s 2).toNat ≤ 511) else True
        else if i < 0x1f92 then
          if i = 0x1f8d then ((gpr s 6) = 0x10002c0d0 ∧ (gpr s 2).toNat ≤ 511) else True
        else if i < 0x1fed then
          if i = 0x1f92 then ((gpr s 7) = 10 ∧ (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2).toNat ≤ 511) else True
        else if i = 0x1fed then ((gpr s 7) = q.rd.signExtend 64) else True
      else if i < 0x20a9 then
        if i < 0x209e then
          if i = 0x1ff2 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64) else True
        else if i < 0x20a3 then
          if i = 0x209e then ((gpr s 7) = q.rd.signExtend 64) else True
        else if i = 0x20a3 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64) else True
      else if i < 0x20ae then
        if i = 0x20a9 then ((gpr s 6) = q.wr.signExtend 64) else True
      else if i < 0x20b3 then
        if i = 0x20ae then ((gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64) else True
      else if i = 0x20b3 then ((gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64 ∧ (gpr s 2) = 1) else True
    else if i < 0x20e6 then
      if i < 0x20cb then
        if i < 0x20c6 then
          if i = 0x20c1 then ((gpr s 6) = q.wr.signExtend 64) else True
        else if i = 0x20c6 then ((gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64) else True
      else if i < 0x20da then
        if i = 0x20cb then ((gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64 ∧ (gpr s 2) = 2) else True
      else if i < 0x20df then
        if i = 0x20da then ((gpr s 7) = 126) else True
      else if i = 0x20df then ((gpr s 0) = 25 ∧ (gpr s 7) = 126) else True
    else if i < 0x20f0 then
      if i < 0x20e9 then
        if i = 0x20e6 then ((gpr s 7) = q.wr.setWidth 64) else True
      else if i < 0x20eb then
        if i = 0x20e9 then ((gpr s 7) = q.wr.setWidth 64) else True
      else if i = 0x20eb then ((gpr s 7) = q.wr.setWidth 64) else True
    else if i < 0x212e then
      if i = 0x20f0 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.wr.setWidth 64) else True
    else if i < 0x2135 then
      if i = 0x212e then ((gpr s 7) = 0x10000317f) else True
    else if i = 0x2135 then ((gpr s 7) = 0x10000317f) else True
  else if i < 0x21fd then
    if i < 0x21db then
      if i < 0x21d0 then
        if i < 0x21b2 then
          if i < 0x2141 then
            if i = 0x213c then ((gpr s 7) = 0x10000317f) else True
          else if i = 0x2141 then ((gpr s 0) = 23 ∧ (gpr s 7) = 0x10000317f) else True
        else if i < 0x21bc then
          if i = 0x21b2 then ((gpr s 7) = 1) else True
        else if i < 0x21c1 then
          if i = 0x21bc then ((gpr s 7) = 127) else True
        else if i = 0x21c1 then ((gpr s 0) = 25 ∧ (gpr s 7) = 127) else True
      else if i < 0x21d6 then
        if i < 0x21d1 then
          if i = 0x21d0 then (PinnedPath (gpr s 7)) else True
        else if i < 0x21d4 then
          if i = 0x21d1 then (PinnedPath (gpr s 7)) else True
        else if i = 0x21d4 then (PinnedPath (gpr s 7)) else True
      else if i < 0x21d8 then
        if i = 0x21d6 then (PinnedPath (gpr s 7)) else True
      else if i < 0x21da then
        if i = 0x21d8 then (PinnedPath (gpr s 7)) else True
      else if i = 0x21da then (PinnedPath (gpr s 7)) else True
    else if i < 0x21ed then
      if i < 0x21e1 then
        if i < 0x21de then
          if i = 0x21db then (PinnedPath (gpr s 7)) else True
        else if i = 0x21de then (PinnedPath (gpr s 7)) else True
      else if i < 0x21e3 then
        if i = 0x21e1 then (PinnedPath (gpr s 7)) else True
      else if i < 0x21e8 then
        if i = 0x21e3 then (PinnedPath (gpr s 7)) else True
      else if i = 0x21e8 then (PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241) else True
    else if i < 0x21f5 then
      if i < 0x21f0 then
        if i = 0x21ed then ((gpr s 0) = 4 ∧ PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241) else True
      else if i < 0x21f2 then
        if i = 0x21f0 then ((gpr s 0) = 4 ∧ PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241) else True
      else if i = 0x21f2 then ((gpr s 0) = q.fd ∧ PinnedPath (gpr s 7)) else True
    else if i < 0x21f8 then
      if i = 0x21f5 then ((gpr s 0) = q.fd ∧ PinnedPath (gpr s 7)) else True
    else if i < 0x21fa then
      if i = 0x21f8 then ((gpr s 0) = q.fd ∧ PinnedPath (gpr s 7)) else True
    else if i = 0x21fa then ((gpr s 0) = q.fd ∧ PinnedPath (gpr s 7)) else True
  else if i < 0x2220 then
    if i < 0x220e then
      if i < 0x2203 then
        if i < 0x2200 then
          if i = 0x21fd then ((gpr s 0) = q.fd ∧ PinnedPath (gpr s 14)) else True
        else if i = 0x2200 then ((gpr s 0) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
      else if i < 0x2206 then
        if i = 0x2203 then ((gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
      else if i < 0x2209 then
        if i = 0x2206 then ((gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
      else if i = 0x2209 then ((gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
    else if i < 0x2219 then
      if i < 0x2211 then
        if i = 0x220e then ((gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
      else if i < 0x2216 then
        if i = 0x2211 then ((gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
      else if i = 0x2216 then ((gpr s 0) = 5 ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14)) else True
    else if i < 0x221b then
      if i = 0x2219 then ((gpr s 0) = 5 ∧ (gpr s 7) = q.fd ∧ PinnedPath (gpr s 14)) else True
    else if i < 0x221e then
      if i = 0x221b then (PinnedPath (gpr s 14)) else True
    else if i = 0x221e then (PinnedPath (gpr s 14)) else True
  else if i < 0x2250 then
    if i < 0x222a then
      if i < 0x2223 then
        if i = 0x2220 then (PinnedPath (gpr s 14)) else True
      else if i < 0x2225 then
        if i = 0x2223 then (PinnedPath (gpr s 14)) else True
      else if i = 0x2225 then (PinnedPath (gpr s 14)) else True
    else if i < 0x222d then
      if i = 0x222a then ((gpr s 7) = 10 ∧ PinnedPath (gpr s 14)) else True
    else if i < 0x2230 then
      if i = 0x222d then ((gpr s 7) = 10 ∧ PinnedPath (gpr s 6)) else True
    else if i = 0x2230 then ((gpr s 7) = 10 ∧ PinnedPath (gpr s 6)) else True
  else if i < 0x2257 then
    if i < 0x2251 then
      if i = 0x2250 then (PairArgs q (gpr s 7) (gpr s 6) (gpr s 2)) else True
    else if i < 0x2254 then
      if i = 0x2251 then (PairArgs q (gpr s 7) (gpr s 6) (gpr s 2)) else True
    else if i = 0x2254 then (PairArgs q (gpr s 7) (gpr s 6) (gpr s 2)) else True
  else if i < 0x225a then
    if i = 0x2257 then (PairArgs q (gpr s 0) (gpr s 6) (gpr s 2)) else True
  else if i < 0x225d then
    if i = 0x225a then (PairArgs q (gpr s 0) (gpr s 7) (gpr s 2)) else True
  else if i = 0x225d then (PairArgs q (gpr s 0) (gpr s 7) (gpr s 6)) else True
 
def visible : List Nat := [0x1072,0x10a4,0x182a,0x185c,0x1929,0x1944,0x1954,0x19e1,0x1a42,0x1a8a,0x1b17,0x1b5c,0x1c43,0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1d9a,0x1dc8,0x1e07,0x1ee8,0x1f92,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x21b2,0x21c1,0x21f0,0x2209,0x2219,0x2230,0x225d]

def frontier (i : Nat) (s : X86.State σ) : List Nat :=
  if i < 0x1cb3 then
    if i < 0x1904 then
      if i < 0x1109 then
        if i < 0x10c5 then
          if i < 0x107a then
            if i < 0x1030 then
              []
            else if i < 0x1074 then
                [0x1072]
              else [0x1072,0x10a4]
          else if i < 0x10a6 then
              [0x10a4]
            else if i < 0x10b1 then
                [0x1072,0x10a4]
              else [0x1072]
        else if i < 0x10e8 then
            if i < 0x10c7 then
              []
            else if i < 0x10e6 then
                [0x1072]
              else []
          else if i < 0x10f0 then
              [0x1072]
            else if i < 0x10f2 then
                []
              else [0x1072]
      else if i < 0x1842 then
          if i < 0x17a7 then
            if i < 0x1750 then
              []
            else if i < 0x17a2 then
                [0x182a,0x185c]
              else []
          else if i < 0x181b then
              [0x182a,0x185c]
            else if i < 0x182f then
                [0x182a]
              else [0x182a,0x185c]
        else if i < 0x18a0 then
            if i < 0x1861 then
              [0x185c]
            else if i < 0x1883 then
                [0x182a,0x185c]
              else []
          else if i < 0x18f2 then
              if i < 0x18ea then
                [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92]
              else [0x1929,0x1a42,0x1c43,0x1d9a]
            else if i < 0x18fb then
                [0x1929,0x1c43,0x1d9a]
              else [0x1929,0x1c43]
    else if i < 0x1a7a then
        if i < 0x19c5 then
          if i < 0x1956 then
            if i < 0x192b then
              [0x1929]
            else if i < 0x1949 then
                [0x1944]
              else [0x1954]
          else if i < 0x19b3 then
              []
            else if i < 0x19bc then
                [0x19e1,0x1b5c,0x1c43,0x1f92]
              else [0x19e1,0x1c43,0x1f92]
        else if i < 0x1a2f then
            if i < 0x19ce then
              [0x19e1,0x1c43]
            else if i < 0x19e6 then
                [0x19e1]
              else []
          else if i < 0x1a44 then
              [0x1a42]
            else if i < 0x1a69 then
                [0x1a8a]
              else [0x1a8a,0x1b17]
      else if i < 0x1c35 then
          if i < 0x1b19 then
            if i < 0x1a8c then
              [0x1a8a]
            else if i < 0x1b0f then
                [0x1a8a,0x1b17]
              else [0x1b17]
          else if i < 0x1b4c then
              []
            else if i < 0x1b61 then
                [0x1b5c]
              else []
        else if i < 0x1c61 then
            if i < 0x1c48 then
              [0x1c43]
            else if i < 0x1c58 then
                [0x1c56]
              else [0x1c6d,0x20a3]
          else if i < 0x1c78 then
              if i < 0x1c6f then
                [0x1c6d]
              else [0x1cc7,0x1ff2]
            else if i < 0x1c87 then
                [0x1cc7]
              else [0x1cb1]
  else if i < 0x1eda then
      if i < 0x1d35 then
        if i < 0x1cd4 then
          if i < 0x1cb9 then
            if i < 0x1cb5 then
              [0x1cc7]
            else if i < 0x1cb7 then
                (if octet s 0 == 0 then [0x1cc7] else [0x1d0e])
              else (if cond s 5 then [0x1d0e] else [0x1cc7])
          else if i < 0x1cc9 then
              [0x1cc7]
            else if i < 0x1ccf then
                [0x1cb1,0x1cc7,0x1d0e]
              else [0x1cc7,0x1d0e]
        else if i < 0x1d03 then
            if i < 0x1cff then
              [0x1cc7]
            else if i < 0x1d01 then
                [0x1d0e]
              else (if octet s 0 == 0 then [0x1cc7] else [0x1d0e])
          else if i < 0x1d05 then
              (if cond s 4 then [0x1cc7] else [0x1d0e])
            else if i < 0x1d10 then
                [0x1d0e]
              else [0x1d2d]
      else if i < 0x1df4 then
          if i < 0x1db4 then
            if i < 0x1d87 then
              []
            else if i < 0x1d9c then
                [0x1d9a]
              else [0x1e07]
          else if i < 0x1dca then
              [0x1dc8]
            else if i < 0x1df1 then
                []
              else (if dword s 15 = 1 then [] else [0x1e07,0x1ee8])
        else if i < 0x1e11 then
            if i < 0x1dfa then
              (if cond s 5 then (if dword s 15 = 1 then [] else [0x1ee8]) else [0x1e07])
            else if i < 0x1e09 then
                [0x1e07]
              else [0x1dc8,0x1e07,0x1ee8]
          else if i < 0x1eaf then
              if i < 0x1e7f then
                [0x1e07,0x1ee8]
              else [0x1f92]
            else if i < 0x1ed6 then
                []
              else (if dword s 15 = 1 then [] else [0x1ee8])
    else if i < 0x20d5 then
        if i < 0x1ff4 then
          if i < 0x1f4c then
            if i < 0x1ee0 then
              (if cond s 5 then [] else [0x1ee8])
            else if i < 0x1eea then
                [0x1ee8]
              else []
          else if i < 0x1f97 then
              [0x1f92]
            else if i < 0x1fe9 then
                []
              else [0x1ff2]
        else if i < 0x20b8 then
            if i < 0x209a then
              []
            else if i < 0x20a5 then
                [0x20a3]
              else [0x20b3]
          else if i < 0x20bd then
              [0x20cb,0x20df]
            else if i < 0x20d0 then
                [0x20cb]
              else [0x20df,0x20f0,0x2141]
      else if i < 0x21d0 then
          if i < 0x20f2 then
            if i < 0x20e3 then
              [0x20df]
            else if i < 0x20eb then
                [0x20f0,0x2141]
              else [0x20f0]
          else if i < 0x2143 then
              [0x2141]
            else if i < 0x21b7 then
                [0x21b2]
              else [0x21c1]
        else if i < 0x221b then
            if i < 0x21f2 then
              [0x21f0]
            else if i < 0x220e then
                [0x2209]
              else [0x2219]
          else if i < 0x2250 then
              if i < 0x2235 then
                [0x2230]
              else []
            else if i < 0x225f then
                [0x225d]
              else []

def following (i : Nat) : List Nat :=
  if i < 0x1cc9 then
    if i < 0x1a42 then
      if i < 0x185c then
        if i < 0x10a4 then
          if i < 0x1072 then
            []
          else if i < 0x1074 then
              [0x1072,0x10a4]
            else []
        else if i < 0x182a then
            if i < 0x10a6 then
              [0x1072,0x10a4]
            else []
          else if i < 0x182f then
              [0x182a,0x185c,0x225d]
            else []
      else if i < 0x1944 then
          if i < 0x1929 then
            if i < 0x1861 then
              [0x182a,0x185c,0x21f0]
            else []
          else if i < 0x192b then
              [0x1944]
            else []
        else if i < 0x19e1 then
            if i < 0x1949 then
              [0x1072,0x1954]
            else []
          else if i < 0x19e6 then
              [0x225d]
            else []
    else if i < 0x1c48 then
        if i < 0x1a8c then
          if i < 0x1a44 then
            [0x1a8a]
          else if i < 0x1a8a then
              []
            else [0x1a8a,0x1b17]
        else if i < 0x1b61 then
            if i < 0x1b5c then
              []
            else [0x225d]
          else if i < 0x1c43 then
              []
            else [0x1c56,0x225d]
      else if i < 0x1c6f then
          if i < 0x1c58 then
            if i < 0x1c56 then
              []
            else [0x1c6d,0x20a3]
          else if i < 0x1c6d then
              []
            else [0x1cc7,0x1ff2]
        else if i < 0x1cb3 then
            if i < 0x1cb1 then
              []
            else [0x1cc7]
          else if i < 0x1cc7 then
              []
            else [0x1cb1,0x1cc7,0x1d0e]
  else if i < 0x20cb then
      if i < 0x1e07 then
        if i < 0x1d2d then
          if i < 0x1d0e then
            []
          else if i < 0x1d10 then
              [0x1d2d]
            else []
        else if i < 0x1d9a then
            if i < 0x1d2f then
              [0x1d2d]
            else []
          else if i < 0x1d9c then
              [0x1e07]
            else []
      else if i < 0x20a3 then
          if i < 0x1f92 then
            if i < 0x1e09 then
              [0x1dc8,0x1e07,0x1ee8]
            else []
          else if i < 0x1f97 then
              [0x225d]
            else []
        else if i < 0x20b3 then
            if i < 0x20a5 then
              [0x20b3]
            else []
          else if i < 0x20b8 then
              [0x20cb,0x20df,0x225d]
            else []
    else if i < 0x21f0 then
        if i < 0x2141 then
          if i < 0x20f0 then
            if i < 0x20d0 then
              [0x20df,0x20f0,0x2141,0x225d]
            else []
          else if i < 0x20f2 then
              [0x2141]
            else []
        else if i < 0x21b2 then
            if i < 0x2143 then
              [0x21b2]
            else []
          else if i < 0x21b7 then
              [0x1072,0x21c1]
            else []
      else if i < 0x2219 then
          if i < 0x2209 then
            if i < 0x21f2 then
              [0x2209]
            else []
          else if i < 0x220e then
              [0x1072,0x2219]
            else []
        else if i < 0x2230 then
            if i < 0x221b then
              [0x2230]
            else []
          else if i < 0x2235 then
              [0x225d]
            else []

def Included (xs ys : List Nat) : Prop := xs.all (fun x => ys.contains x) = true

def Progress (i : Nat) (s t : X86.State σ) : Prop :=
  if i ∈ visible then frontier i s = [i] ∧ Included (frontier (indexOfPc t.RIP) t) (following i)
  else Included (frontier (indexOfPc t.RIP) t) (frontier i s)

structure Certificate (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] where
  instr : Startup.Site σ
  bound : instr.start < 0x2324
  placed : instr.atImage image
  maintain : ∀ (q : Resources) (s t : X86.State σ), Slots q instr.start s → Facts q instr.start s →
    (instr.eff s).Holds s t → Facts q (indexOfPc t.RIP) t
  flow : ∀ s t, (instr.eff s).Holds s t → Progress instr.start s t

private def certifyAt {c : Region} (part : c.found image) (i : Nat)
    {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (raw : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (bound : i < 0x2324) (safe : ∀ (q : Resources) (s t : X86.State σ), Slots q i s → Facts q i s →
      (op s).Holds s t → Facts q (indexOfPc t.RIP) t)
    (flow : ∀ s t, (op s).Holds s t → Progress i s t) : Certificate σ :=
  ⟨checked i bs run,bound,fun s mapped ready ok =>
    run s ready (Wrapper.slice (p := pcAt c.base) (bytes := c.bytes)
      (slice_code ToolsElf.startup mapped part) (i-c.base) _ raw |>
        fun code => show CodeIn (codeRange (pcAt i) bs) s by rwa [base] at code) ok,safe,flow⟩

variable [DataModel σ] [StackModel σ]

private noncomputable def ins1030 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1030
    (test_r64_r64_effect_step 0x100001030 0x48 0xd2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1033 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1033 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1033 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1033
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001033) (jcc_rel32_effect_step 0x100001033 4 0xd2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x110b else pcAt 0x1039)) t
      split
      · exact True.intro
      · change Sink q (gpr s 7) at inv
        have v7 := inv
        change Sink q (gpr t 7)
        have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w7]
        exact v7) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x110b else pcAt 0x1039)) t) (frontier 0x1033 s)
      cases branch : cond s 4
      · exact (show Included [0x1072] [0x1072] from rfl)
      · exact (show Included [] [0x1072] from rfl))

private noncomputable def ins1039 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1039
    (push_r64_effect_step_data 0x100001039 0x55 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x103a from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x103a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins103a : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x103a
    (mov_r64_r64_effect_step 0x10000103a 0x48 0xe5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x103d from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x103d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins103d : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x103d
    (push_r64_rex_effect_step_data 0x10000103d 0x41 0x57 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x103f from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x103f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins103f : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x103f
    (push_r64_rex_effect_step_data 0x10000103f 0x41 0x56 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1041 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1041 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1041 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1041
    (push_r64_effect_step_data 0x100001041 0x53 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1042 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1042 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1042 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1042
    (push_r64_effect_step_data 0x100001042 0x50 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1043 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1043 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1043 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1043
    (mov_r64_r64_effect_step 0x100001043 0x49 0xd1 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1046 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 9,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1046 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1046 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1046
    (mov_r64_r64_effect_step 0x100001046 0x49 0xf2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1049 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 10,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1049 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1049 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1049
    (mov_r64_r64_effect_step 0x100001049 0x48 0xfb (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x104c from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 7) at inv
      have v7 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 7 := e.writes
      rw [w3]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x104c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins104c : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x104c
    (xor_r32_r32_rex_effect_step 0x10000104c 0x45 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x104f from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 8,.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x104f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins104f : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x104f
    (lea_r64_effect_step 0x10000104f 0x4c (by decide) 6 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1053 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1053 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1053 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1053
    (nop_m_effect_step 0x100001053 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1060 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1060 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1060 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1060
    (lea_r64_effect_step 0x100001060 0x4b (by decide) 6 (.sib 10 (some 8) 0 .none) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1064 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1064 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1064 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1064
    (mov_r64_r64_effect_step 0x100001064 0x4c 0xca (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1067 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1067 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1067 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1067
    (sub_r64_r64_effect_step 0x100001067 0x4c 0xc2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x106a from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x106a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins106a : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x106a
    (mov_r32_imm32_effect_step 0x10000106a 0xb8 (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x106f from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change (gpr t 0) = 1 ∧ Sink q (gpr t 3)
      have w0 : gpr t 0 = 0x1 := e.writes
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w3]
      exact ⟨rfl,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x106f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins106f : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x106f
    (mov_r64_r64_effect_step 0x10000106f 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1072 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 1 ∧ Sink q (gpr s 3) at inv
      obtain ⟨v0,v3⟩ := inv
      change (gpr t 0) = 1 ∧ Sink q (gpr t 7) ∧ Sink q (gpr t 3)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 3 := e.writes
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w7,w3]
      exact ⟨v0,v3,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1072 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1074 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1074
    (cmp_r64_imm8_effect_step 0x100001074 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1078 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1078 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072,0x10a4] [0x1072,0x10a4] from rfl))

private noncomputable def ins1078 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1078
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001078) (jcc_rel8_effect_step 0x100001078 5 0x56) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x10d0 else pcAt 0x107a)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x10d0 else pcAt 0x107a)) t) (frontier 0x1078 s)
      cases branch : cond s 5
      · exact (show Included [0x10a4] [0x1072,0x10a4] from rfl)
      · exact (show Included [0x1072] [0x1072,0x10a4] from rfl))

private noncomputable def ins107a : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x107a
    (mov_m32_r32_low_effect_step_data 0x10000107a 3 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x107d from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by simp [movM32R32LowEffect]) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x107d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins107d : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x107d
    (mov_m32_imm32_effect_step_data 0x10000107d (.base 5 (.d8 0xe4)) (by decide) (by decide) (by decide) 0x4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1084 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by simp [movM32Imm32Effect]) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1084 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins1084 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1084
    (nop_m_effect_step 0x100001084 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1090 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1090 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins1090 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1090
    (mov_r32_imm32_effect_step 0x100001090 0xbe (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1095 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change (gpr t 6) = 1 ∧ Sink q (gpr t 3)
      have w6 : gpr t 6 = 0x1 := e.writes
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w6,w3]
      exact ⟨rfl,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1095 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins1095 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1095
    (mov_r32_imm32_effect_step 0x100001095 0xb8 (by decide) 0x1e)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x109a from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 1 ∧ Sink q (gpr s 3) at inv
      obtain ⟨v6,v3⟩ := inv
      change (gpr t 0) = 30 ∧ (gpr t 6) = 1 ∧ Sink q (gpr t 3)
      have w0 : gpr t 0 = 0x1e := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w6,w3]
      exact ⟨rfl,v6,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x109a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins109a : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x109a
    (mov_r64_r64_effect_step 0x10000109a 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x109d from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ Sink q (gpr s 3) at inv
      obtain ⟨v0,v6,v3⟩ := inv
      change (gpr t 0) = 30 ∧ (gpr t 6) = 1 ∧ Sink q (gpr t 3)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w6,w3]
      exact ⟨v0,v6,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x109d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins109d : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x109d
    (mov_r64_imm32_effect_step 0x10000109d 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10a4 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ Sink q (gpr s 3) at inv
      obtain ⟨v0,v6,v3⟩ := inv
      change (gpr t 0) = 30 ∧ (gpr t 6) = 1 ∧ (gpr t 2) = (-1) ∧ Sink q (gpr t 3)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0xffffffffffffffff := e.writes
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w0,w6,w2,w3]
      exact ⟨v0,v6,rfl,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10a4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x10a4] [0x10a4] from rfl))

private noncomputable def ins10a6 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10a6
    (cmp_r64_imm8_effect_step 0x1000010a6 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10aa from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10aa from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072,0x10a4] [0x1072,0x10a4] from rfl))

private noncomputable def ins10aa (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10aa
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010aa) (jcc_rel8_effect_step 0x1000010aa 4 0xe4) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1090 else pcAt 0x10ac)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1090 else pcAt 0x10ac)) t) (frontier 0x10aa s)
      cases branch : cond s 4
      · exact (show Included [0x1072,0x10a4] [0x1072,0x10a4] from rfl)
      · exact (show Included [0x10a4] [0x1072,0x10a4] from rfl))

private noncomputable def ins10ac : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10ac
    (test_r64_r64_effect_step 0x1000010ac 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10af from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10af from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072,0x10a4] [0x1072,0x10a4] from rfl))

private noncomputable def ins10af (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10af
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010af) (jcc_rel8_effect_step 0x1000010af 4 0xdf) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1090 else pcAt 0x10b1)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1090 else pcAt 0x10b1)) t) (frontier 0x10af s)
      cases branch : cond s 4
      · exact (show Included [0x1072] [0x1072,0x10a4] from rfl)
      · exact (show Included [0x10a4] [0x1072,0x10a4] from rfl))

private noncomputable def ins10b1 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10b1
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000010b1 8 0x4c (by decide) 0xf8 (by decide) c))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10b5 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10b5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10b5 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10b5
    (shr_r64_imm8_effect_step 0x1000010b5 0x48 0xe8 0x3f (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10b9 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10b9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10b9 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10b9
    (mov_r32_imm32_effect_step 0x1000010b9 0xb9 (by decide) 0x2)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10be from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10be from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10be : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10be
    (sub_r32_r32_effect_step 0x1000010be 0xc1 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10c0 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 1,.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10c0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10c0 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10c0
    (test_r8_imm8_low_effect_step 0x1000010c0 0xc1 0x1 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10c3 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10c3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10c3 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10c3
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010c3) (jcc_rel8_effect_step 0x1000010c3 4 0x3b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1100 else pcAt 0x10c5)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1100 else pcAt 0x10c5)) t) (frontier 0x10c3 s)
      cases branch : cond s 4
      · exact (show Included [] [0x1072] from rfl)
      · exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10c5 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10c5
    (jmp_rel8_effect_step_data 0x1000010c5 0x4b (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1112 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1112 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins10c7 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10c7
    (nop_m_effect_step 0x1000010c7 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10d0 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10d0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10d0 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10d0
    (mov_r32_imm32_effect_step 0x1000010d0 0xb9 (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10d5 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10d5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10d5 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10d5
    (test_r64_r64_effect_step 0x1000010d5 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10d8 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10d8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10d8 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10d8
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010d8) (jcc_rel8_effect_step 0x1000010d8 8 0xe) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x10e8 else pcAt 0x10da)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x10e8 else pcAt 0x10da)) t) (frontier 0x10d8 s)
      cases branch : cond s 8
      · exact (show Included [0x1072] [0x1072] from rfl)
      · exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10da (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10da
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010da) (jcc_rel8_effect_step 0x1000010da 4 0x16) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x10f2 else pcAt 0x10dc)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x10f2 else pcAt 0x10dc)) t) (frontier 0x10da s)
      cases branch : cond s 4
      · exact (show Included [0x1072] [0x1072] from rfl)
      · exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10dc : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10dc
    (add_r64_r64_effect_step 0x1000010dc 0x49 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10df from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 8,.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10df from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10df : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10df
    (xor_r32_r32_effect_step 0x1000010df 0xc9 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10e1 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 1,.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10e1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10e1 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10e1
    (test_r8_imm8_low_effect_step 0x1000010e1 0xc1 0x1 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10e4 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10e4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10e4 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10e4
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010e4) (jcc_rel8_effect_step 0x1000010e4 4 0x1a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1100 else pcAt 0x10e6)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1100 else pcAt 0x10e6)) t) (frontier 0x10e4 s)
      cases branch : cond s 4
      · exact (show Included [] [0x1072] from rfl)
      · exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10e6 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10e6
    (jmp_rel8_effect_step_data 0x1000010e6 0x2a (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1112 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1112 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins10e8 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10e8
    (mov_r64_r64_effect_step 0x1000010e8 0x49 0xc7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10eb from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10eb from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10eb : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10eb
    (test_r8_imm8_low_effect_step 0x1000010eb 0xc1 0x1 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10ee from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10ee from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10ee (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10ee
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010ee) (jcc_rel8_effect_step 0x1000010ee 4 0x10) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1100 else pcAt 0x10f0)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1100 else pcAt 0x10f0)) t) (frontier 0x10ee s)
      cases branch : cond s 4
      · exact (show Included [] [0x1072] from rfl)
      · exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10f0 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10f0
    (jmp_rel8_effect_step_data 0x1000010f0 0x20 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1112 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1112 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins10f2 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10f2
    (mov_r64_imm32_effect_step 0x1000010f2 0x49 0xc7 (by decide) (by decide) (by decide) 0xfffffffb)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10f9 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10f9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10f9 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10f9
    (test_r8_imm8_low_effect_step 0x1000010f9 0xc1 0x1 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x10fc from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x10fc from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins10fc (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10fc
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010fc) (jcc_rel8_effect_step 0x1000010fc 5 0x14) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1112 else pcAt 0x10fe)) t
      split
      · exact True.intro
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1112 else pcAt 0x10fe)) t) (frontier 0x10fc s)
      cases branch : cond s 5
      · exact (show Included [0x1072] [0x1072] from rfl)
      · exact (show Included [] [0x1072] from rfl))

private noncomputable def ins10fe : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x10fe
    (nop_66_effect_step 0x1000010fe)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1100 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1100 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1100 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1100
    (cmp_r64_r64_effect_step 0x100001100 0x4d 0xc8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1103 from e.rip, decodePc _ (by decide)]
      change Sink q (gpr s 3) at inv
      have v3 := inv
      change Sink q (gpr t 3)
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1103 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1103 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1103
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001103) (jcc_rel32_effect_step 0x100001103 2 0xffffff57) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 2 then pcAt 0x1060 else pcAt 0x1109)) t
      split
      · change Sink q (gpr s 3) at inv
        have v3 := inv
        change Sink q (gpr t 3)
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 2 then pcAt 0x1060 else pcAt 0x1109)) t) (frontier 0x1103 s)
      cases branch : cond s 2
      · exact (show Included [] [0x1072] from rfl)
      · exact (show Included [0x1072] [0x1072] from rfl))

private noncomputable def ins1109 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1109
    (jmp_rel8_effect_step_data 0x100001109 0xa (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1115 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1115 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins110b : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x110b
    (xor_r32_r32_rex_effect_step 0x10000110b 0x45 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x110e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x110e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins110e : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x110e
    (mov_r64_r64_effect_step 0x10000110e 0x4c 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1111 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1111 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1112 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1112
    (mov_r64_r64_effect_step 0x100001112 0x4d 0xf8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1115 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1115 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1115 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1115
    (add_r64_imm8_effect_step 0x100001115 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1119 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1119 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1119 : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x1119
    (pop_r64_effect_step_data 0x100001119 0x5b (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x111a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x111a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins111a : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x111a
    (pop_r64_rex_effect_step_data 0x10000111a 0x41 0x5e (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x111c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x111c from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins111c : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x111c
    (pop_r64_rex_effect_step_data 0x10000111c 0x41 0x5f (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x111e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x111e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins111e : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x111e
    (pop_r64_effect_step_data 0x10000111e 0x5d (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x111f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x111f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins111f : Certificate σ :=
  certifyAt (σ := σ) fullFound 0x111f
    (mov_r64_r64_effect_step 0x10000111f 0x4c 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1122 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1122 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1750 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1750
    (push_r64_effect_step_data 0x100001750 0x55 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1751 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1751 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1751 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1751
    (mov_r64_r64_effect_step 0x100001751 0x48 0xe5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1754 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1754 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1754 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1754
    (push_r64_rex_effect_step_data 0x100001754 0x41 0x57 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1756 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1756 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1756 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1756
    (push_r64_rex_effect_step_data 0x100001756 0x41 0x56 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1758 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1758 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1758 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1758
    (push_r64_rex_effect_step_data 0x100001758 0x41 0x55 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x175a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x175a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins175a : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x175a
    (push_r64_rex_effect_step_data 0x10000175a 0x41 0x54 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x175c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x175c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins175c : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x175c
    (push_r64_effect_step_data 0x10000175c 0x53 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x175d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x175d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins175d : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x175d
    (sub_r64_imm8_effect_step 0x10000175d 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1761 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1761 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1761 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1761
    (mov_r32_imm32_rex_effect_step 0x100001761 0x41 0xbc (by decide) (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1767 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1767 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1767 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1767
    (xor_r32_r32_effect_step 0x100001767 0xdb (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1769 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1769 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1769 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1769
    (nop_m_effect_step 0x100001769 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1770 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1770 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1770 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1770
    (mov_r64_r64_effect_step 0x100001770 0x49 0xde (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1773 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1773 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1773 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1773
    (shl_r64_imm8_effect_step 0x100001773 0x49 0xe6 0x5 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1777 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1777 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1777 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1777
    (lea_r64_effect_step 0x100001777 0x48 (by decide) 0 (.rip 0xa8a2) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x177e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x177e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins177e : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x177e
    (mov_r64_m64_effect_step_data 0x10000177e 0x4d (by decide) 7 (.sib 14 (some 0) 0 .none) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1782 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1782 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1782 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1782
    (mov_r64_r64_effect_step 0x100001782 0x4c 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1785 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1785 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1785 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1785
    (call_rel32_effect_step_data 0x100001785 0xfffff7e6 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0xf70 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0xf70 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x182a,0x185c] from rfl))

private noncomputable def ins178a : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x178a
    (mov_r64_r64_effect_step 0x10000178a 0x49 0xc5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x178d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x178d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins178d : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x178d
    (xor_r32_r32_effect_step 0x10000178d 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x178f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x178f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins178f : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x178f
    (cmp_r64_imm32_effect_step 0x10000178f 0x49 0xfd 0xff (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1796 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1796 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1796 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1796
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001796) (jcc_rel8_effect_step 0x100001796 6 0x18) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 6 then pcAt 0x17b0 else pcAt 0x1798)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 6 then pcAt 0x17b0 else pcAt 0x1798)) t) (frontier 0x1796 s)
      cases branch : cond s 6
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1798 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1798
    (xor_r32_r32_effect_step 0x100001798 0xc9 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x179a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x179a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins179a : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x179a
    (test_r8_r8_effect_step 0x10000179a 0xc9 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x179c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x179c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins179c (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x179c
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000179c) (jcc_rel32_effect_step 0x10000179c 5 0xd1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1873 else pcAt 0x17a2)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1873 else pcAt 0x17a2)) t) (frontier 0x179c s)
      cases branch : cond s 5
      · exact (show Included [] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17a2 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17a2
    (jmp_rel32_effect_step_data 0x1000017a2 0xdc (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1883 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1883 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins17a7 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17a7
    (nop_m_effect_step 0x1000017a7 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17b0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17b0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17b0 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17b0
    (mov_r32_imm32_effect_step 0x1000017b0 0xba (by decide) 0x6)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17b5 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17b5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17b5 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17b5
    (mov_r64_r64_effect_step 0x1000017b5 0x4c 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17b8 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17b8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17b8 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17b8
    (lea_r64_effect_step 0x1000017b8 0x48 (by decide) 6 (.rip 0x194f) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17bf from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17bf from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17bf (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17bf
    (call_rel32_effect_step_data 0x1000017bf 0xfffff7fc (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0xfc0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0xfc0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x182a,0x185c] from rfl))

private noncomputable def ins17c4 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17c4
    (test_r32_r32_effect_step 0x1000017c4 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17c6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17c6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17c6 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17c6
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017c6) (jcc_rel8_effect_step 0x1000017c6 4 0x7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x17cf else pcAt 0x17c8)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x17cf else pcAt 0x17c8)) t) (frontier 0x17c6 s)
      cases branch : cond s 4
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17c8 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17c8
    (xor_r32_r32_effect_step 0x1000017c8 0xc9 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17ca from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17ca from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17ca (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17ca
    (jmp_rel32_effect_step_data 0x1000017ca 0x9e (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x186d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x186d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17cf : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17cf
    (mov_m32_r32_effect_step_data 0x1000017cf 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17d3 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17d3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17d3 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17d3
    (lea_r64_effect_step 0x1000017d3 0x49 (by decide) 2 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17d7 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17d7 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17d7 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17d7
    (lea_r64_effect_step 0x1000017d7 0x4c (by decide) 4 (.rip 0x2a8f2) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17de from e.rip, decodePc _ (by decide)]
      change (gpr t 12) = 0x10002c0d0
      have w12 : gpr t 12 = 0x10002c0d0 := e.writes
      rw [w12]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17de from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17de : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17de
    (mov_r64_r64_effect_step 0x1000017de 0x4c 0xe7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17e1 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = 0x10002c0d0 at inv
      have v12 := inv
      change (gpr t 12) = 0x10002c0d0
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w12]
      exact v12) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17e1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17e1 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17e1
    (mov_m64_r64_effect_step_data 0x1000017e1 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17e5 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = 0x10002c0d0 at inv
      have v12 := inv
      change (gpr t 12) = 0x10002c0d0
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by simp [movM64R64Effect]) rfl
      rw [w12]
      exact v12) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17e5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17e5 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17e5
    (mov_r64_r64_effect_step 0x1000017e5 0x4c 0xfe (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17e8 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = 0x10002c0d0 at inv
      have v12 := inv
      change (gpr t 12) = 0x10002c0d0
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w12]
      exact v12) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17e8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17e8 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17e8
    (call_rel32_effect_step_data 0x1000017e8 0xfffff703 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0xef0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0xef0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x182a,0x185c] from rfl))

private noncomputable def ins17ed : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17ed
    (cmp_r64_imm8_effect_step 0x1000017ed 0x49 0xfd 0x7 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17f1 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = 0x10002c0d0 at inv
      have v12 := inv
      change (gpr t 12) = 0x10002c0d0
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w12]
      exact v12) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17f1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17f1 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17f1
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017f1) (jcc_rel8_effect_step 0x1000017f1 2 0x4f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 2 then pcAt 0x1842 else pcAt 0x17f3)) t
      split
      · exact True.intro
      · change (gpr s 12) = 0x10002c0d0 at inv
        have v12 := inv
        change (gpr t 12) = 0x10002c0d0
        have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w12]
        exact v12) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 2 then pcAt 0x1842 else pcAt 0x17f3)) t) (frontier 0x17f1 s)
      cases branch : cond s 2
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17f3 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17f3
    (mov_r64_r64_effect_step 0x1000017f3 0x4c 0xe6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17f6 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = 0x10002c0d0 at inv
      have v12 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 12 := e.writes
      rw [w6]
      exact v12) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17f6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17f6 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17f6
    (mov_r32_imm32_rex_effect_step 0x1000017f6 0x41 0xbc (by decide) (by decide) 0x6)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x17fc from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x17fc from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17fc (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17fc
    (jmp_rel8_effect_step_data 0x1000017fc 0x16 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1814 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1814 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins17fe : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x17fe
    (nop_66_effect_step 0x1000017fe)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1800 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1800 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1800 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1800
    (lea_r64_effect_step 0x100001800 0x48 (by decide) 6 (.rip 0x2a8c9) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1807 from e.rip, decodePc _ (by decide)]
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = 0x10002c0d0 := e.writes
      rw [w6]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1807 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1807 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1807
    (mov_m8_imm8_rex_effect_step_data 0x100001807 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x2f)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x180c from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [movM8Imm8RexEffect]) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x180c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins180c : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x180c
    (inc_r64_effect_step 0x10000180c 0x49 0xc4 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x180f from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 12,.flags,.rip]; decide) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x180f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins180f : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x180f
    (cmp_r64_r64_effect_step 0x10000180f 0x4d 0xe5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1812 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1812 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1812 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1812
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001812) (jcc_rel8_effect_step 0x100001812 4 0x2e) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1842 else pcAt 0x1814)) t
      split
      · exact True.intro
      · change (gpr s 6) = 0x10002c0d0 at inv
        have v6 := inv
        change (gpr t 6) = 0x10002c0d0
        have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w6]
        exact v6) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1842 else pcAt 0x1814)) t) (frontier 0x1812 s)
      cases branch : cond s 4
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1814 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1814
    (cmp_m8_imm8_rex_effect_step_data 0x100001814 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x2f)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1819 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1819 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1819 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1819
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001819) (jcc_rel8_effect_step 0x100001819 5 0xf1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x180c else pcAt 0x181b)) t
      split
      · change (gpr s 6) = 0x10002c0d0 at inv
        have v6 := inv
        change (gpr t 6) = 0x10002c0d0
        have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w6]
        exact v6
      · change (gpr s 6) = 0x10002c0d0 at inv
        have v6 := inv
        change (gpr t 6) = 0x10002c0d0
        have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w6]
        exact v6) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x180c else pcAt 0x181b)) t) (frontier 0x1819 s)
      cases branch : cond s 5
      · exact (show Included [0x182a] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins181b : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x181b
    (mov_m8_imm8_rex_effect_step_data 0x10000181b 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1820 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [movM8Imm8RexEffect]) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1820 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a] [0x182a] from rfl))

private noncomputable def ins1820 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1820
    (mov_r32_imm32_effect_step 0x100001820 0xbf (by decide) 0xc)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1825 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 7) = 12 ∧ (gpr t 6) = 0x10002c0d0
      have w7 : gpr t 7 = 0xc := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6]
      exact ⟨rfl,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1825 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a] [0x182a] from rfl))

private noncomputable def ins1825 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1825
    (mov_r32_imm32_effect_step 0x100001825 0xba (by decide) 0x1ed)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x182a from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 12 ∧ (gpr s 6) = 0x10002c0d0 at inv
      obtain ⟨v7,v6⟩ := inv
      change (gpr t 7) = 12 ∧ (gpr t 6) = 0x10002c0d0 ∧ (gpr t 2) = 493
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x1ed := e.writes
      rw [w7,w6,w2]
      exact ⟨v7,v6,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x182a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a] [0x182a] from rfl))

private noncomputable def ins182a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x182a
    (call_rel32_effect_step_data 0x10000182a 0xa21 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 12 ∧ (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2) = 493 at inv
      obtain ⟨v7,v6,v2⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .mkdir v7 v6 v2) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x182a] = [0x182a] ∧ Included [0x225d] [0x182a,0x185c,0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins182f : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x182f
    (test_r64_r64_effect_step 0x10000182f 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1832 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1832 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1832 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1832
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001832) (jcc_rel8_effect_step 0x100001832 9 0xcc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 9 then pcAt 0x1800 else pcAt 0x1834)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 9 then pcAt 0x1800 else pcAt 0x1834)) t) (frontier 0x1832 s)
      cases branch : cond s 9
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1834 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1834
    (cmp_r64_imm8_effect_step 0x100001834 0x48 0xf8 0xef (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1838 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1838 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1838 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1838
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001838) (jcc_rel8_effect_step 0x100001838 4 0xc6) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1800 else pcAt 0x183a)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1800 else pcAt 0x183a)) t) (frontier 0x1838 s)
      cases branch : cond s 4
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins183a : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x183a
    (xor_r32_r32_effect_step 0x10000183a 0xc9 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x183c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x183c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins183c : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x183c
    (mov_r32_m32_effect_step_data 0x10000183c 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1840 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1840 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1840 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1840
    (jmp_rel8_effect_step_data 0x100001840 0x2b (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x186d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x186d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1842 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1842
    (lea_r64_effect_step 0x100001842 0x48 (by decide) 0 (.rip 0xa7d7) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1849 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1849 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x185c] [0x185c] from rfl))

private noncomputable def ins1849 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1849
    (mov_r32_m32_effect_step_data 0x100001849 0x41 (by decide) 6 (.sib 14 (some 0) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x184e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x184e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x185c] [0x185c] from rfl))

private noncomputable def ins184e : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x184e
    (mov_r64_m64_effect_step_data 0x10000184e 0x49 (by decide) 2 (.sib 14 (some 0) 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1853 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1853 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x185c] [0x185c] from rfl))

private noncomputable def ins1853 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1853
    (mov_r64_m64_effect_step_data 0x100001853 0x49 (by decide) 1 (.sib 14 (some 0) 0 (.d8 0x18)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1858 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1858 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x185c] [0x185c] from rfl))

private noncomputable def ins1858 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1858
    (mov_r64_m64_effect_step_data 0x100001858 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x185c from e.rip, decodePc _ (by decide)]
      change PinnedPath (memLoad s.external (gpr s 5 + (-0x38#64)) 64) at slot
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x38#64)) 64) := e.writes
      rw [w7]
      exact slot) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x185c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x185c] [0x185c] from rfl))

private noncomputable def ins185c (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x185c
    (call_rel32_effect_step_data 0x10000185c 0x96f (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21d0 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21d0 from e.rip,decodePc _ (by decide)]
      exact (show [0x185c] = [0x185c] ∧ Included [0x21f0] [0x182a,0x185c,0x21f0] from ⟨rfl,rfl⟩))

private noncomputable def ins1861 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1861
    (test_r32_r32_effect_step 0x100001861 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1863 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1863 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1863 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1863
    (mov_r32_m32_effect_step_data 0x100001863 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1867 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1867 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1867 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1867
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001867 4 0x44 (by decide) 0xe0 (by decide) c))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x186b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x186b from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins186b : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x186b
    (mov_r8_imm8_effect_step 0x10000186b 0xb1 (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x186d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x186d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins186d : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x186d
    (xor_r32_r32_effect_step 0x10000186d 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x186f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x186f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins186f : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x186f
    (test_r8_r8_effect_step 0x10000186f 0xc9 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1871 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1871 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1871 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1871
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001871) (jcc_rel8_effect_step 0x100001871 4 0x10) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1883 else pcAt 0x1873)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1883 else pcAt 0x1873)) t) (frontier 0x1871 s)
      cases branch : cond s 4
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl)
      · exact (show Included [] [0x182a,0x185c] from rfl))

private noncomputable def ins1873 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1873
    (inc_r64_effect_step 0x100001873 0x48 0xc3 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1876 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1876 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1876 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1876
    (mov_r32_r32_rex_effect_step 0x100001876 0x44 0xe0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1879 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1879 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1879 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1879
    (cmp_r64_imm8_effect_step 0x100001879 0x48 0xfb 0x4 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x187d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x187d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins187d (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x187d
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000187d) (jcc_rel32_effect_step 0x10000187d 5 0xfffffeed) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1770 else pcAt 0x1883)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1770 else pcAt 0x1883)) t) (frontier 0x187d s)
      cases branch : cond s 5
      · exact (show Included [] [0x182a,0x185c] from rfl)
      · exact (show Included [0x182a,0x185c] [0x182a,0x185c] from rfl))

private noncomputable def ins1883 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1883
    (add_r64_imm8_effect_step 0x100001883 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1887 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1887 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1887 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1887
    (pop_r64_effect_step_data 0x100001887 0x5b (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1888 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1888 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1888 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1888
    (pop_r64_rex_effect_step_data 0x100001888 0x41 0x5c (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x188a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x188a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins188a : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x188a
    (pop_r64_rex_effect_step_data 0x10000188a 0x41 0x5d (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x188c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x188c from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins188c : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x188c
    (pop_r64_rex_effect_step_data 0x10000188c 0x41 0x5e (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x188e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x188e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins188e : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x188e
    (pop_r64_rex_effect_step_data 0x10000188e 0x41 0x5f (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1890 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1890 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1890 : Certificate σ :=
  certifyAt (σ := σ) installerFound 0x1890
    (pop_r64_effect_step_data 0x100001890 0x5d (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1891 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1891 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins18a0 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18a0
    (push_r64_effect_step_data 0x1000018a0 0x55 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18a1 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18a1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18a1 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18a1
    (mov_r64_r64_effect_step 0x1000018a1 0x48 0xe5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18a4 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18a4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18a4 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18a4
    (push_r64_rex_effect_step_data 0x1000018a4 0x41 0x57 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18a6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18a6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18a6 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18a6
    (push_r64_rex_effect_step_data 0x1000018a6 0x41 0x56 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18a8 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18a8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18a8 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18a8
    (push_r64_rex_effect_step_data 0x1000018a8 0x41 0x55 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18aa from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18aa from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18aa : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18aa
    (push_r64_rex_effect_step_data 0x1000018aa 0x41 0x54 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18ac from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18ac from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18ac : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18ac
    (push_r64_effect_step_data 0x1000018ac 0x53 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18ad from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18ad from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18ad : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18ad
    (sub_r64_imm32_effect_step 0x1000018ad 0x48 0xec 0x98 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18b4 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18b4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18b4 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18b4
    (mov_r32_r32_effect_step 0x1000018b4 0xf2 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18b6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18b6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18b6 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18b6
    (mov_r32_r32_effect_step 0x1000018b6 0xfb (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18b8 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18b8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18b8 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18b8
    (lea_r64_effect_step 0x1000018b8 0x48 (by decide) 6 (.rip 0x1a811) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18bf from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18bf from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18bf : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18bf
    (lea_r64_effect_step 0x1000018bf 0x48 (by decide) 1 (.rip 0x2a80a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18c6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18c6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18c6 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18c6
    (lea_r64_effect_step 0x1000018c6 0x4c (by decide) 0 (.rip 0x3e953) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18cd from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18cd from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18cd : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18cd
    (lea_r64_effect_step 0x1000018cd 0x4c (by decide) 1 (.rip 0x2e93c) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18d4 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18d4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18d4 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18d4
    (call_rel32_effect_step_data 0x1000018d4 0xffffeb67 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x440 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x440 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18d9 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18d9
    (test_r32_r32_effect_step 0x1000018d9 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18db from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18db from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18db (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18db
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018db) (jcc_rel32_effect_step 0x1000018db 4 0xba) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x199b else pcAt 0x18e1)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x199b else pcAt 0x18e1)) t) (frontier 0x18db s)
      cases branch : cond s 4
      · exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl)
      · exact (show Included [] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18e1 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18e1
    (cmp_r32_imm8_effect_step 0x1000018e1 0xfb 0x2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18e4 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18e4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18e4 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18e4
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018e4) (jcc_rel32_effect_step 0x1000018e4 15 0xc9) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 15 then pcAt 0x19b3 else pcAt 0x18ea)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 15 then pcAt 0x19b3 else pcAt 0x18ea)) t) (frontier 0x18e4 s)
      cases branch : cond s 15
      · exact (show Included [0x1929,0x1a42,0x1c43,0x1d9a] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl)
      · exact (show Included [0x19e1,0x1b5c,0x1c43,0x1f92] [0x1929,0x19e1,0x1a42,0x1b5c,0x1c43,0x1d9a,0x1f92] from rfl))

private noncomputable def ins18ea : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18ea
    (test_r32_r32_effect_step 0x1000018ea 0xdb (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18ec from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18ec from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x1a42,0x1c43,0x1d9a] [0x1929,0x1a42,0x1c43,0x1d9a] from rfl))

private noncomputable def ins18ec (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18ec
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018ec) (jcc_rel32_effect_step 0x1000018ec 4 0x13d) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1a2f else pcAt 0x18f2)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1a2f else pcAt 0x18f2)) t) (frontier 0x18ec s)
      cases branch : cond s 4
      · exact (show Included [0x1929,0x1c43,0x1d9a] [0x1929,0x1a42,0x1c43,0x1d9a] from rfl)
      · exact (show Included [0x1a42] [0x1929,0x1a42,0x1c43,0x1d9a] from rfl))

private noncomputable def ins18f2 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18f2
    (cmp_r32_imm8_effect_step 0x1000018f2 0xfb 0x1 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18f5 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18f5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x1c43,0x1d9a] [0x1929,0x1c43,0x1d9a] from rfl))

private noncomputable def ins18f5 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18f5
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018f5) (jcc_rel32_effect_step 0x1000018f5 4 0x48c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1d87 else pcAt 0x18fb)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1d87 else pcAt 0x18fb)) t) (frontier 0x18f5 s)
      cases branch : cond s 4
      · exact (show Included [0x1929,0x1c43] [0x1929,0x1c43,0x1d9a] from rfl)
      · exact (show Included [0x1d9a] [0x1929,0x1c43,0x1d9a] from rfl))

private noncomputable def ins18fb : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18fb
    (cmp_r32_imm8_effect_step 0x1000018fb 0xfb 0x2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x18fe from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x18fe from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929,0x1c43] [0x1929,0x1c43] from rfl))

private noncomputable def ins18fe (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x18fe
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018fe) (jcc_rel32_effect_step 0x1000018fe 5 0x331) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1c35 else pcAt 0x1904)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1c35 else pcAt 0x1904)) t) (frontier 0x18fe s)
      cases branch : cond s 5
      · exact (show Included [0x1929] [0x1929,0x1c43] from rfl)
      · exact (show Included [0x1c43] [0x1929,0x1c43] from rfl))

private noncomputable def ins1904 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1904
    (lea_r64_effect_step 0x100001904 0x48 (by decide) 7 (.rip 0x2e905) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x190b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x190b from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929] [0x1929] from rfl))

private noncomputable def ins190b (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x190b
    (call_rel32_effect_step_data 0x10000190b 0xfffff660 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0xf70 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0xf70 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1929] from rfl))

private noncomputable def ins1910 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1910
    (mov_r64_r64_effect_step 0x100001910 0x49 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1913 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1913 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929] [0x1929] from rfl))

private noncomputable def ins1913 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1913
    (lea_r64_effect_step 0x100001913 0x48 (by decide) 7 (.rip 0x2a7b6) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x191a from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 0x10002c0d0
      have w7 : gpr t 7 = 0x10002c0d0 := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x191a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929] [0x1929] from rfl))

private noncomputable def ins191a : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x191a
    (mov_r32_imm32_effect_step 0x10000191a 0xbe (by decide) 0x241)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x191f from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 at inv
      have v7 := inv
      change (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0x241
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = 0x241 := e.writes
      rw [w7,w6]
      exact ⟨v7,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x191f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929] [0x1929] from rfl))

private noncomputable def ins191f : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x191f
    (mov_r32_imm32_effect_step 0x10000191f 0xba (by decide) 0x1a4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1924 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241 at inv
      obtain ⟨v7,v6⟩ := inv
      change (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0x241 ∧ (gpr t 2) = 420
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x1a4 := e.writes
      rw [w7,w6,w2]
      exact ⟨v7,v6,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1924 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929] [0x1929] from rfl))

private noncomputable def ins1924 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1924
    (mov_r32_imm32_effect_step 0x100001924 0xb8 (by decide) 0x4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1929 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241 ∧ (gpr s 2) = 420 at inv
      obtain ⟨v7,v6,v2⟩ := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0x241 ∧ (gpr t 2) = 420
      have w0 : gpr t 0 = 0x4 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7,w6,w2]
      exact ⟨rfl,v7,v6,v2⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1929 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1929] [0x1929] from rfl))

private noncomputable def ins192b : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x192b
    (mov_r64_r64_effect_step 0x10000192b 0x48 0xc3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x192e from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd at inv
      have v0 := inv
      change (gpr t 3) = q.fd
      have w3 : gpr t 3 = gpr s 0 := e.writes
      rw [w3]
      exact v0) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x192e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1944] [0x1944] from rfl))

private noncomputable def ins192e : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x192e
    (test_r64_r64_effect_step 0x10000192e 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1931 from e.rip, decodePc _ (by decide)]
      change (gpr s 3) = q.fd at inv
      have v3 := inv
      change (gpr t 3) = q.fd
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1931 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1944] [0x1944] from rfl))

private noncomputable def ins1931 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1931
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001931) (jcc_rel32_effect_step 0x100001931 8 0x5fa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1f31 else pcAt 0x1937)) t
      split
      · exact True.intro
      · change (gpr s 3) = q.fd at inv
        have v3 := inv
        change (gpr t 3) = q.fd
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w3]
        exact v3) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1f31 else pcAt 0x1937)) t) (frontier 0x1931 s)
      cases branch : cond s 8
      · exact (show Included [0x1944] [0x1944] from rfl)
      · exact (show Included [] [0x1944] from rfl))

private noncomputable def ins1937 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1937
    (lea_r64_effect_step 0x100001937 0x48 (by decide) 6 (.rip 0x2e8d2) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x193e from e.rip, decodePc _ (by decide)]
      change (gpr s 3) = q.fd at inv
      have v3 := inv
      change (gpr t 3) = q.fd ∧ (gpr t 6) = 0x100030210
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = 0x100030210 := e.writes
      rw [w3,w6]
      exact ⟨v3,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x193e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1944] [0x1944] from rfl))

private noncomputable def ins193e : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x193e
    (mov_r64_r64_effect_step 0x10000193e 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1941 from e.rip, decodePc _ (by decide)]
      change (gpr s 3) = q.fd ∧ (gpr s 6) = 0x100030210 at inv
      obtain ⟨v3,v6⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 6) = 0x100030210 ∧ (gpr t 3) = q.fd
      have w7 : gpr t 7 = gpr s 3 := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6,w3]
      exact ⟨v3,v6,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1941 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1944] [0x1944] from rfl))

private noncomputable def ins1941 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1941
    (mov_r64_r64_effect_step 0x100001941 0x4c 0xc2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1944 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100030210 ∧ (gpr s 3) = q.fd at inv
      obtain ⟨v7,v6,v3⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 6) = 0x100030210 ∧ (gpr t 3) = q.fd
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w7,w6,w3]
      exact ⟨v7,v6,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1944 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1944] [0x1944] from rfl))

private noncomputable def ins1944 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1944
    (call_rel32_effect_step_data 0x100001944 0xfffff6e7 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1030 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100030210 ∧ (gpr s 3) = q.fd at inv
      obtain ⟨v7,v6,v3⟩ := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      rw [w7]
      exact .inl v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1030 from e.rip,decodePc _ (by decide)]
      exact (show [0x1944] = [0x1944] ∧ Included [0x1072] [0x1072,0x1954] from ⟨rfl,rfl⟩))

private noncomputable def ins1949 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1949
    (mov_r64_r64_effect_step 0x100001949 0x49 0xc6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x194c from e.rip, decodePc _ (by decide)]
      change (gpr s 3) = q.fd at inv
      have v3 := inv
      change (gpr t 3) = q.fd
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
      rw [w3]
      exact v3) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x194c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1954] [0x1954] from rfl))

private noncomputable def ins194c : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x194c
    (mov_r32_imm32_effect_step 0x10000194c 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1951 from e.rip, decodePc _ (by decide)]
      change (gpr s 3) = q.fd at inv
      have v3 := inv
      change (gpr t 0) = 5 ∧ (gpr t 3) = q.fd
      have w0 : gpr t 0 = 0x5 := e.writes
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w3]
      exact ⟨rfl,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1951 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1954] [0x1954] from rfl))

private noncomputable def ins1951 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1951
    (mov_r64_r64_effect_step 0x100001951 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1954 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 5 ∧ (gpr s 3) = q.fd at inv
      obtain ⟨v0,v3⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.fd
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 3 := e.writes
      rw [w0,w7]
      exact ⟨v0,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1954 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1954] [0x1954] from rfl))

private noncomputable def ins1956 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1956
    (test_r64_r64_effect_step 0x100001956 0x4d 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1959 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1959 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1959 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1959
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001959) (jcc_rel32_effect_step 0x100001959 8 0x681) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1fe0 else pcAt 0x195f)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1fe0 else pcAt 0x195f)) t) (frontier 0x1959 s)
      cases branch : cond s 8
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins195f : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x195f
    (lea_r64_effect_step 0x10000195f 0x48 (by decide) 3 (.rip 0xa69a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1966 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1966 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1966 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1966
    (lea_r64_effect_step 0x100001966 0x48 (by decide) 6 (.rip 0x17a8) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x196d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x196d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins196d : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x196d
    (mov_r64_r64_effect_step 0x10000196d 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1970 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1970 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1970 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1970
    (call_rel32_effect_step_data 0x100001970 0xfffff81b (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1975 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1975
    (mov_r64_r64_effect_step 0x100001975 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1978 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1978 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1978 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1978
    (mov_r64_r64_effect_step 0x100001978 0x4c 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x197b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x197b from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins197b (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x197b
    (call_rel32_effect_step_data 0x10000197b 0xfffff9b0 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1330 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1330 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1980 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1980
    (lea_r64_effect_step 0x100001980 0x48 (by decide) 6 (.rip 0x1823) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1987 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1987 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1987 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1987
    (mov_r64_r64_effect_step 0x100001987 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x198a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x198a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins198a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x198a
    (call_rel32_effect_step_data 0x10000198a 0xfffff801 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins198f : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x198f
    (lea_r64_effect_step 0x10000198f 0x48 (by decide) 6 (.rip 0x2a73a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1996 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1996 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1996 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x1996
    (jmp_rel32_effect_step_data 0x100001996 0x287 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c22 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c22 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins199b : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x199b
    (lea_r64_effect_step 0x10000199b 0x48 (by decide) 7 (.rip 0xa65e) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19a2 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19a2 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19a2 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19a2
    (lea_r64_effect_step 0x1000019a2 0x48 (by decide) 6 (.rip 0x189a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19a9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19a9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19a9 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19a9
    (call_rel32_effect_step_data 0x1000019a9 0xfffff7e2 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19ae (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19ae
    (jmp_rel32_effect_step_data 0x1000019ae 0x6cf (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2082 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2082 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19b3 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19b3
    (cmp_r32_imm8_effect_step 0x1000019b3 0xfb 0x3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19b6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19b6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x19e1,0x1b5c,0x1c43,0x1f92] [0x19e1,0x1b5c,0x1c43,0x1f92] from rfl))

private noncomputable def ins19b6 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19b6
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019b6) (jcc_rel32_effect_step 0x1000019b6 4 0x190) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1b4c else pcAt 0x19bc)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1b4c else pcAt 0x19bc)) t) (frontier 0x19b6 s)
      cases branch : cond s 4
      · exact (show Included [0x19e1,0x1c43,0x1f92] [0x19e1,0x1b5c,0x1c43,0x1f92] from rfl)
      · exact (show Included [0x1b5c] [0x19e1,0x1b5c,0x1c43,0x1f92] from rfl))

private noncomputable def ins19bc : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19bc
    (cmp_r32_imm8_effect_step 0x1000019bc 0xfb 0x4 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19bf from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19bf from e.rip,decodePc _ (by decide)]
      exact (show Included [0x19e1,0x1c43,0x1f92] [0x19e1,0x1c43,0x1f92] from rfl))

private noncomputable def ins19bf (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19bf
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019bf) (jcc_rel32_effect_step 0x1000019bf 4 0x4ba) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1e7f else pcAt 0x19c5)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1e7f else pcAt 0x19c5)) t) (frontier 0x19bf s)
      cases branch : cond s 4
      · exact (show Included [0x19e1,0x1c43] [0x19e1,0x1c43,0x1f92] from rfl)
      · exact (show Included [0x1f92] [0x19e1,0x1c43,0x1f92] from rfl))

private noncomputable def ins19c5 : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19c5
    (cmp_r32_imm8_effect_step 0x1000019c5 0xfb 0x5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19c8 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19c8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x19e1,0x1c43] [0x19e1,0x1c43] from rfl))

private noncomputable def ins19c8 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body18a0Found 0x19c8
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019c8) (jcc_rel32_effect_step 0x1000019c8 5 0x267) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1c35 else pcAt 0x19ce)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1c35 else pcAt 0x19ce)) t) (frontier 0x19c8 s)
      cases branch : cond s 5
      · exact (show Included [0x19e1] [0x19e1,0x1c43] from rfl)
      · exact (show Included [0x1c43] [0x19e1,0x1c43] from rfl))

private noncomputable def ins19ce : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19ce
    (lea_r64_effect_step 0x1000019ce 0x48 (by decide) 6 (.rip 0x2a6fb) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19d5 from e.rip, decodePc _ (by decide)]
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = 0x10002c0d0 := e.writes
      rw [w6]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19d5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x19e1] [0x19e1] from rfl))

private noncomputable def ins19d5 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19d5
    (lea_r64_effect_step 0x1000019d5 0x48 (by decide) 2 (.rip 0x3e844) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19dc from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0 ∧ (gpr t 2) = 0x100040220
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x100040220 := e.writes
      rw [w6,w2]
      exact ⟨v6,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19dc from e.rip,decodePc _ (by decide)]
      exact (show Included [0x19e1] [0x19e1] from rfl))

private noncomputable def ins19dc : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19dc
    (mov_r32_imm32_effect_step 0x1000019dc 0xbf (by decide) 0xf)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19e1 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2) = 0x100040220 at inv
      obtain ⟨v6,v2⟩ := inv
      change (gpr t 7) = 15 ∧ (gpr t 6) = 0x10002c0d0 ∧ (gpr t 2) = 0x100040220
      have w7 : gpr t 7 = 0xf := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6,w2]
      exact ⟨rfl,v6,v2⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19e1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x19e1] [0x19e1] from rfl))

private noncomputable def ins19e1 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19e1
    (call_rel32_effect_step_data 0x1000019e1 0x86a (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 15 ∧ (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2) = 0x100040220 at inv
      obtain ⟨v7,v6,v2⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .rename v7 v6 v2) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x19e1] = [0x19e1] ∧ Included [0x225d] [0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins19e6 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19e6
    (test_r64_r64_effect_step 0x1000019e6 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19e9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19e9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19e9 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19e9
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019e9) (jcc_rel32_effect_step 0x1000019e9 8 0x551) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1f40 else pcAt 0x19ef)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1f40 else pcAt 0x19ef)) t) (frontier 0x19e9 s)
      cases branch : cond s 8
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins19ef : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19ef
    (lea_r64_effect_step 0x1000019ef 0x48 (by decide) 3 (.rip 0xa60a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19f6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19f6 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19f6 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19f6
    (lea_r64_effect_step 0x1000019f6 0x48 (by decide) 6 (.rip 0x1825) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19fd from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19fd from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins19fd : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x19fd
    (mov_r64_r64_effect_step 0x1000019fd 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a00 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a00 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a00 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a00
    (call_rel32_effect_step_data 0x100001a00 0xfffff78b (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a05 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a05
    (lea_r64_effect_step 0x100001a05 0x48 (by decide) 6 (.rip 0x2a6c4) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a0c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a0c from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a0c : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a0c
    (mov_r64_r64_effect_step 0x100001a0c 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a0f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a0f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a0f (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a0f
    (call_rel32_effect_step_data 0x100001a0f 0xfffff77c (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a14 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a14
    (lea_r64_effect_step 0x100001a14 0x48 (by decide) 6 (.rip 0x177f) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a1b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a1b from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a1b : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a1b
    (mov_r64_r64_effect_step 0x100001a1b 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a1e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a1e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a1e (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a1e
    (call_rel32_effect_step_data 0x100001a1e 0xfffff76d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a23 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a23
    (lea_r64_effect_step 0x100001a23 0x48 (by decide) 6 (.rip 0x3e7f6) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a2a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a2a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a2a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a2a
    (jmp_rel32_effect_step_data 0x100001a2a 0x1f3 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c22 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c22 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1a2f : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a2f
    (lea_r64_effect_step 0x100001a2f 0x48 (by decide) 7 (.rip 0x2a69a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a36 from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 0x10002c0d0
      have w7 : gpr t 7 = 0x10002c0d0 := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a36 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a42] [0x1a42] from rfl))

private noncomputable def ins1a36 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a36
    (xor_r32_r32_rex_effect_step 0x100001a36 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a39 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 at inv
      have v7 := inv
      change (gpr t 7) = 0x10002c0d0
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a39 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a42] [0x1a42] from rfl))

private noncomputable def ins1a39 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a39
    (mov_r32_imm32_effect_step 0x100001a39 0xb8 (by decide) 0x4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a3e from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 at inv
      have v7 := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0
      have w0 : gpr t 0 = 0x4 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a3e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a42] [0x1a42] from rfl))

private noncomputable def ins1a3e : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a3e
    (xor_r32_r32_effect_step 0x100001a3e 0xf6 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a40 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 at inv
      obtain ⟨v0,v7⟩ := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 6,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.flags,.rip]; decide) rfl
      have w6 : gpr t 6 = (dword s 6 ^^^ dword s 6).setWidth 64 := e.writes
      rw [w0,w7,w6]
      exact ⟨v0,v7,by rw [BitVec.xor_self]; rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a40 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a42] [0x1a42] from rfl))

private noncomputable def ins1a40 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a40
    (xor_r32_r32_effect_step 0x100001a40 0xd2 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a42 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 at inv
      obtain ⟨v0,v7,v6⟩ := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0 ∧ (gpr t 2) = 0
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = (dword s 2 ^^^ dword s 2).setWidth 64 := e.writes
      rw [w0,w7,w6,w2]
      exact ⟨v0,v7,v6,by rw [BitVec.xor_self]; rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a42 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a42] [0x1a42] from rfl))

private noncomputable def ins1a44 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a44
    (mov_r64_r64_effect_step 0x100001a44 0x49 0xc6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a47 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd at inv
      have v0 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 0 := e.writes
      rw [w14]
      exact v0) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a47 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a47 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a47
    (test_r64_r64_effect_step 0x100001a47 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a4a from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a4a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a4a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a4a
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a4a) (jcc_rel32_effect_step 0x100001a4a 8 0x472) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1ec2 else pcAt 0x1a50)) t
      split
      · exact True.intro
      · change (gpr s 14) = q.fd at inv
        have v14 := inv
        change (gpr t 14) = q.fd
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1ec2 else pcAt 0x1a50)) t) (frontier 0x1a4a s)
      cases branch : cond s 8
      · exact (show Included [0x1a8a] [0x1a8a] from rfl)
      · exact (show Included [] [0x1a8a] from rfl))

private noncomputable def ins1a50 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a50
    (mov_r32_imm32_effect_step 0x100001a50 0xb8 (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a55 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a55 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a55 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a55
    (mov_m64_r64_effect_step_data 0x100001a55 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a59 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by simp [movM64R64Effect]) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a59 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a59 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a59
    (lea_r64_effect_step 0x100001a59 0x4c (by decide) 7 (.rip 0x3e8f0) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a60 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      have w15 : gpr t 15 = 0x100040350 := e.writes
      rw [w14,w15]
      exact ⟨v14,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a60 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a60 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a60
    (lea_r64_effect_step 0x100001a60 0x4c (by decide) 5 (.rip 0xa599) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a67 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a67 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a67 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a67
    (jmp_rel8_effect_step_data 0x100001a67 0x11 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a7a from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a7a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a69 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a69
    (nop_m_effect_step 0x100001a69 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a70 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a70 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a70 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a70
    (mov_r8_imm8_effect_step 0x100001a70 0xb0 (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a72 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a72 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a72 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a72
    (test_r8_r8_effect_step 0x100001a72 0xc0 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a74 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a74 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a74 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a74
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a74) (jcc_rel32_effect_step 0x100001a74 4 0x95) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1b0f else pcAt 0x1a7a)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1b0f else pcAt 0x1a7a)) t) (frontier 0x1a74 s)
      cases branch : cond s 4
      · exact (show Included [0x1a8a] [0x1a8a,0x1b17] from rfl)
      · exact (show Included [0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a7a : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a7a
    (mov_r32_imm32_effect_step 0x100001a7a 0xba (by decide) 0x2000)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a7f from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 2) = 8192
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x2000 := e.writes
      rw [w14,w15,w2]
      exact ⟨v14,v15,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a7f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a7f : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a7f
    (mov_r32_imm32_effect_step 0x100001a7f 0xb8 (by decide) 0xb)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a84 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192 at inv
      obtain ⟨v14,v15,v2⟩ := inv
      change (gpr t 0) = 11 ∧ (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 2) = 8192
      have w0 : gpr t 0 = 0xb := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w14,w15,w2]
      exact ⟨rfl,v14,v15,v2⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a84 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a84 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a84
    (mov_r64_r64_effect_step 0x100001a84 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a87 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 11 ∧ (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192 at inv
      obtain ⟨v0,v14,v15,v2⟩ := inv
      change (gpr t 0) = 11 ∧ (gpr t 7) = q.fd ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 14) = q.fd
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 14 := e.writes
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w7,w15,w2,w14]
      exact ⟨v0,v14,v15,v2,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a87 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a87 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a87
    (mov_r64_r64_effect_step 0x100001a87 0x4c 0xfe (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a8a from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 11 ∧ (gpr s 7) = q.fd ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd at inv
      obtain ⟨v0,v7,v15,v2,v14⟩ := inv
      change (gpr t 0) = 11 ∧ (gpr t 7) = q.fd ∧ (gpr t 6) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 15 := e.writes
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w0,w7,w6,w2,w14,w15]
      exact ⟨v0,v7,v15,v2,v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a8a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a] [0x1a8a] from rfl))

private noncomputable def ins1a8c : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a8c
    (mov_r64_r64_effect_step 0x100001a8c 0x49 0xc4 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a8f from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a8f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a8f : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a8f
    (test_r64_r64_effect_step 0x100001a8f 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a92 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a92 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a92 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a92
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a92) (jcc_rel8_effect_step 0x100001a92 8 0x5c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1af0 else pcAt 0x1a94)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1af0 else pcAt 0x1a94)) t) (frontier 0x1a92 s)
      cases branch : cond s 8
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl)
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a94 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a94
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a94) (jcc_rel8_effect_step 0x100001a94 4 0x6f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1b05 else pcAt 0x1a96)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1b05 else pcAt 0x1a96)) t) (frontier 0x1a94 s)
      cases branch : cond s 4
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl)
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a96 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a96
    (xor_r32_r32_effect_step 0x100001a96 0xdb (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1a98 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1a98 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a98 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a98
    (jmp_rel8_effect_step_data 0x100001a98 0x21 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1abb from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1abb from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1a9a : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1a9a
    (nop_m_effect_step 0x100001a9a [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1aa0 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1aa0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1aa0 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1aa0
    (mov_r64_r64_effect_step 0x100001aa0 0x4c 0xef (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1aa3 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1aa3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1aa3 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1aa3
    (mov_r32_imm32_effect_step 0x100001aa3 0xbe (by decide) 0xa)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1aa8 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1aa8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1aa8 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1aa8
    (call_rel32_effect_step_data 0x100001aa8 0xfffff763 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1210 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1210 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1aad : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1aad
    (movzx_r32_m16_rex_effect_step_data 0x100001aad 0x42 (by decide) 0 (.sib 3 (some 15) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ab3 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ab3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ab3 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ab3
    (add_r64_r64_effect_step 0x100001ab3 0x48 0xc3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ab6 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ab6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ab6 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ab6
    (cmp_r64_r64_effect_step 0x100001ab6 0x4c 0xe3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ab9 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ab9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ab9 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ab9
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ab9) (jcc_rel8_effect_step 0x100001ab9 13 0xb5) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 13 then pcAt 0x1a70 else pcAt 0x1abb)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 13 then pcAt 0x1a70 else pcAt 0x1abb)) t) (frontier 0x1ab9 s)
      cases branch : cond s 13
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl)
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1abb : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1abb
    (lea_r64_effect_step 0x100001abb 0x4a (by decide) 6 (.sib 3 (some 15) 0 .none) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1abf from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1abf from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1abf : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1abf
    (add_r64_imm8_effect_step 0x100001abf 0x48 0xc6 0xb (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ac3 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ac3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ac3 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ac3
    (mov_r64_r64_effect_step 0x100001ac3 0x4c 0xef (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ac6 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ac6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ac6 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ac6
    (call_rel32_effect_step_data 0x100001ac6 0xfffff6c5 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1acb : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1acb
    (cmp_m8_imm8_rex_effect_step_data 0x100001acb 0x42 (by decide) (.sib 3 (some 15) 0 (.d8 0xa)) (by decide) (by decide) (by decide) 0x4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ad1 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ad1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ad1 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ad1
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ad1) (jcc_rel8_effect_step 0x100001ad1 5 0xcd) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1aa0 else pcAt 0x1ad3)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1aa0 else pcAt 0x1ad3)) t) (frontier 0x1ad1 s)
      cases branch : cond s 5
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl)
      · exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ad3 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ad3
    (mov_r64_r64_effect_step 0x100001ad3 0x4c 0xef (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ad6 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ad6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ad6 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ad6
    (mov_r32_imm32_effect_step 0x100001ad6 0xbe (by decide) 0x2f)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1adb from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1adb from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1adb (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1adb
    (call_rel32_effect_step_data 0x100001adb 0xfffff730 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1210 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1210 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ae0 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ae0
    (jmp_rel8_effect_step_data 0x100001ae0 0xbe (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1aa0 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1aa0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1ae2 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1ae2
    (nop_m_effect_step 0x100001ae2 [0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1af0 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1af0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1af0 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1af0
    (lea_r64_effect_step 0x100001af0 0x48 (by decide) 7 (.rip 0x15fb) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1af7 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1af7 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1af7 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1af7
    (mov_r64_r64_effect_step 0x100001af7 0x4c 0xe6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1afa from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1afa from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1afa (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1afa
    (call_rel32_effect_step_data 0x100001afa 0x771 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1aff : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1aff
    (xor_r32_r32_effect_step 0x100001aff 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b01 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b01 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1b01 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b01
    (mov_m64_r64_effect_step_data 0x100001b01 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b05 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by simp [movM64R64Effect]) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by simp [movM64R64Effect]) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b05 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1b05 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b05
    (xor_r32_r32_effect_step 0x100001b05 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b07 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b07 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1b07 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b07
    (test_r8_r8_effect_step 0x100001b07 0xc0 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b09 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w15]
      exact ⟨v14,v15⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b09 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1b09 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b09
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b09) (jcc_rel32_effect_step 0x100001b09 5 0xffffff6b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1a7a else pcAt 0x1b0f)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w15]
        exact ⟨v14,v15⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
        obtain ⟨v14,v15⟩ := inv
        change (gpr t 14) = q.fd
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1a7a else pcAt 0x1b0f)) t) (frontier 0x1b09 s)
      cases branch : cond s 5
      · exact (show Included [0x1b17] [0x1a8a,0x1b17] from rfl)
      · exact (show Included [0x1a8a] [0x1a8a,0x1b17] from rfl))

private noncomputable def ins1b0f : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b0f
    (mov_r32_imm32_effect_step 0x100001b0f 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b14 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 0) = 5 ∧ (gpr t 14) = q.fd
      have w0 : gpr t 0 = 0x5 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w14]
      exact ⟨rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b14 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1b17] [0x1b17] from rfl))

private noncomputable def ins1b14 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b14
    (mov_r64_r64_effect_step 0x100001b14 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b17 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 5 ∧ (gpr s 14) = q.fd at inv
      obtain ⟨v0,v14⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.fd
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 14 := e.writes
      rw [w0,w7]
      exact ⟨v0,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b17 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1b17] [0x1b17] from rfl))

private noncomputable def ins1b19 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b19
    (mov_r64_m64_effect_step_data 0x100001b19 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b1d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b1d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b1d : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b1d
    (test_r32_r32_rex_effect_step 0x100001b1d 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b20 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b20 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b20 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b20
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b20) (jcc_rel32_effect_step 0x100001b20 4 0x55f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x2085 else pcAt 0x1b26)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x2085 else pcAt 0x1b26)) t) (frontier 0x1b20 s)
      cases branch : cond s 4
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1b26 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b26
    (cmp_m64_imm8_effect_step_data 0x100001b26 0x48 (by decide) (.rip 0xa4da) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b2e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b2e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b2e (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b2e
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b2e) (jcc_rel32_effect_step 0x100001b2e 5 0x551) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x2085 else pcAt 0x1b34)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x2085 else pcAt 0x1b34)) t) (frontier 0x1b2e s)
      cases branch : cond s 5
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1b34 : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b34
    (lea_r64_effect_step 0x100001b34 0x48 (by decide) 7 (.rip 0xa4c5) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b3b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b3b from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b3b : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b3b
    (lea_r64_effect_step 0x100001b3b 0x48 (by decide) 6 (.rip 0x14cb) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b42 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b42 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b42 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b42
    (call_rel32_effect_step_data 0x100001b42 0xfffff649 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b47 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body19ceFound 0x1b47
    (jmp_rel32_effect_step_data 0x100001b47 0x539 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b4c : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b4c
    (lea_r64_effect_step 0x100001b4c 0x48 (by decide) 6 (.rip 0x2a57d) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b53 from e.rip, decodePc _ (by decide)]
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = 0x10002c0d0 := e.writes
      rw [w6]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b53 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1b5c] [0x1b5c] from rfl))

private noncomputable def ins1b53 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b53
    (lea_r64_effect_step 0x100001b53 0x48 (by decide) 2 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b57 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 6) = 0x10002c0d0
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w6]
      exact v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b57 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1b5c] [0x1b5c] from rfl))

private noncomputable def ins1b57 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b57
    (mov_r32_imm32_effect_step 0x100001b57 0xbf (by decide) 0x8)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b5c from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 at inv
      have v6 := inv
      change (gpr t 7) = 8 ∧ (gpr t 6) = 0x10002c0d0
      have w7 : gpr t 7 = 0x8 := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6]
      exact ⟨rfl,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b5c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1b5c] [0x1b5c] from rfl))

private noncomputable def ins1b5c (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b5c
    (call_rel32_effect_step_data 0x100001b5c 0x6ef (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 8 ∧ (gpr s 6) = 0x10002c0d0 at inv
      obtain ⟨v7,v6⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .stat v7 v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x1b5c] = [0x1b5c] ∧ Included [0x225d] [0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins1b61 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b61
    (test_r64_r64_effect_step 0x100001b61 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b64 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b64 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b64 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b64
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b64) (jcc_rel32_effect_step 0x100001b64 8 0x3a7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1f11 else pcAt 0x1b6a)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1f11 else pcAt 0x1b6a)) t) (frontier 0x1b64 s)
      cases branch : cond s 8
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1b6a : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b6a
    (mov_r32_imm32_effect_step 0x100001b6a 0xb8 (by decide) 0xf000)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b6f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b6f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b6f : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b6f
    (and_r32_m32_effect_step_data 0x100001b6f 0 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b72 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b72 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b72 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b72
    (cmp_eax_imm32_effect_step 0x100001b72 0x4000)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b77 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b77 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b77 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b77
    (lea_r64_effect_step 0x100001b77 0x48 (by decide) 0 (.rip 0x175b) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b7e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b7e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b7e : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b7e
    (lea_r64_effect_step 0x100001b7e 0x48 (by decide) 6 (.rip 0x1788) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b85 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b85 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b85 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b85
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100001b85 4 0x48 (by decide) 0xf0 (by decide) c))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b89 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b89 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b89 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b89
    (lea_r64_effect_step 0x100001b89 0x48 (by decide) 3 (.rip 0xa470) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b90 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b90 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b90 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b90
    (mov_r64_r64_effect_step 0x100001b90 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b93 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b93 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b93 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b93
    (call_rel32_effect_step_data 0x100001b93 0xfffff5f8 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b98 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b98
    (lea_r64_effect_step 0x100001b98 0x48 (by decide) 6 (.rip 0x1693) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1b9f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1b9f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1b9f : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1b9f
    (mov_r64_r64_effect_step 0x100001b9f 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ba2 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ba2 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ba2 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1ba2
    (call_rel32_effect_step_data 0x100001ba2 0xfffff5e9 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ba7 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1ba7
    (mov_r32_m32_low_effect_step_data 0x100001ba7 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1baa from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1baa from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1baa : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1baa
    (shr_r32_imm8_effect_step 0x100001baa 0xee 0x6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bad from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bad from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bad : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bad
    (and_r32_imm8_effect_step 0x100001bad 0xe6 0x7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bb0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bb0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bb0 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bb0
    (mov_r64_r64_effect_step 0x100001bb0 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bb3 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bb3 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bb3 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bb3
    (mov_r32_imm32_effect_step 0x100001bb3 0xba (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bb8 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bb8 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bb8 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bb8
    (call_rel32_effect_step_data 0x100001bb8 0xfffff933 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x14f0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x14f0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bbd : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bbd
    (mov_r32_m32_low_effect_step_data 0x100001bbd 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bc0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bc0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bc0 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bc0
    (shr_r32_imm8_effect_step 0x100001bc0 0xee 0x3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bc3 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bc3 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bc3 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bc3
    (and_r32_imm8_effect_step 0x100001bc3 0xe6 0x7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bc6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bc6 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bc6 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bc6
    (mov_r64_r64_effect_step 0x100001bc6 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bc9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bc9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bc9 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bc9
    (mov_r32_imm32_effect_step 0x100001bc9 0xba (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bce from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bce from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bce (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bce
    (call_rel32_effect_step_data 0x100001bce 0xfffff91d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x14f0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x14f0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bd3 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bd3
    (mov_r32_m32_low_effect_step_data 0x100001bd3 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bd6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bd6 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bd6 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bd6
    (and_r32_imm8_effect_step 0x100001bd6 0xe6 0x7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bd9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bd9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bd9 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bd9
    (mov_r64_r64_effect_step 0x100001bd9 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bdc from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bdc from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bdc : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bdc
    (mov_r32_imm32_effect_step 0x100001bdc 0xba (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1be1 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1be1 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1be1 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1be1
    (call_rel32_effect_step_data 0x100001be1 0xfffff90a (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x14f0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x14f0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1be6 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1be6
    (lea_r64_effect_step 0x100001be6 0x48 (by decide) 6 (.rip 0x15c8) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bed from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bed from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bed : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bed
    (mov_r64_r64_effect_step 0x100001bed 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bf0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bf0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bf0 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bf0
    (call_rel32_effect_step_data 0x100001bf0 0xfffff59b (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bf5 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bf5
    (mov_r32_m32_low_effect_step_data 0x100001bf5 6 (.base 5 (.d8 0x94)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bf8 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bf8 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bf8 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bf8
    (mov_r64_r64_effect_step 0x100001bf8 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1bfb from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1bfb from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1bfb (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1bfb
    (call_rel32_effect_step_data 0x100001bfb 0xfffff670 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c00 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c00
    (lea_r64_effect_step 0x100001c00 0x48 (by decide) 6 (.rip 0x1418) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c07 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c07 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c07 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c07
    (mov_r64_r64_effect_step 0x100001c07 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c0a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c0a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c0a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c0a
    (call_rel32_effect_step_data 0x100001c0a 0xfffff581 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c0f : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c0f
    (mov_r64_m64_effect_step_data 0x100001c0f 0x48 (by decide) 6 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c13 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c13 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c13 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c13
    (mov_r64_r64_effect_step 0x100001c13 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c16 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c16 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c16 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c16
    (call_rel32_effect_step_data 0x100001c16 0xfffff655 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c1b : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c1b
    (lea_r64_effect_step 0x100001c1b 0x48 (by decide) 6 (.rip 0x1450) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c22 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c22 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c22 : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c22
    (mov_r64_r64_effect_step 0x100001c22 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c25 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c25 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c25 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c25
    (call_rel32_effect_step_data 0x100001c25 0xfffff566 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c2a : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c2a
    (mov_r32_imm32_rex_effect_step 0x100001c2a 0x41 0xbf (by decide) (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c30 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c30 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c30 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1b4cFound 0x1c30
    (jmp_rel32_effect_step_data 0x100001c30 0x450 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1c35 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c35
    (xor_r32_r32_rex_effect_step 0x100001c35 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c38 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c38 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c43] [0x1c43] from rfl))

private noncomputable def ins1c38 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c38
    (lea_r64_effect_step 0x100001c38 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c3c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c3c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c43] [0x1c43] from rfl))

private noncomputable def ins1c3c : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c3c
    (mov_r32_imm32_effect_step 0x100001c3c 0xbf (by decide) 0x1b)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c41 from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 27
      have w7 : gpr t 7 = 0x1b := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c41 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c43] [0x1c43] from rfl))

private noncomputable def ins1c41 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c41
    (xor_r32_r32_effect_step 0x100001c41 0xd2 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c43 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 27 at inv
      have v7 := inv
      change (gpr t 7) = 27 ∧ (gpr t 2) = 0
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = (dword s 2 ^^^ dword s 2).setWidth 64 := e.writes
      rw [w7,w2]
      exact ⟨v7,by rw [BitVec.xor_self]; rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c43 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c43] [0x1c43] from rfl))

private noncomputable def ins1c43 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c43
    (call_rel32_effect_step_data 0x100001c43 0x608 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 27 ∧ (gpr s 2) = 0 at inv
      obtain ⟨v7,v2⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .pipe v7 v2) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x1c43] = [0x1c43] ∧ Included [0x225d] [0x1c56,0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins1c48 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c48
    (test_r64_r64_effect_step 0x100001c48 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c4b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c4b from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c56] [0x1c56] from rfl))

private noncomputable def ins1c4b (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c4b
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c4b) (jcc_rel32_effect_step 0x100001c4b 8 0x2cc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1f1d else pcAt 0x1c51)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1f1d else pcAt 0x1c51)) t) (frontier 0x1c4b s)
      cases branch : cond s 8
      · exact (show Included [0x1c56] [0x1c56] from rfl)
      · exact (show Included [] [0x1c56] from rfl))

private noncomputable def ins1c51 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c51
    (mov_r32_imm32_effect_step 0x100001c51 0xb8 (by decide) 0x16)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c56 from e.rip, decodePc _ (by decide)]
      change (gpr t 0) = 22
      have w0 : gpr t 0 = 0x16 := e.writes
      rw [w0]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c56 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c56] [0x1c56] from rfl))

private noncomputable def ins1c58 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c58
    (test_r64_r64_effect_step 0x100001c58 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c5b from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.pid at inv
      have v0 := inv
      change (gpr t 0) = q.pid
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w0]
      exact v0) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c5b from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c6d,0x20a3] [0x1c6d,0x20a3] from rfl))

private noncomputable def ins1c5b (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c5b
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c5b) (jcc_rel32_effect_step 0x100001c5b 4 0x439) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x209a else pcAt 0x1c61)) t
      split
      · exact True.intro
      · change (gpr s 0) = q.pid at inv
        have v0 := inv
        change (gpr t 0) = q.pid
        have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w0]
        exact v0) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x209a else pcAt 0x1c61)) t) (frontier 0x1c5b s)
      cases branch : cond s 4
      · exact (show Included [0x1c6d] [0x1c6d,0x20a3] from rfl)
      · exact (show Included [0x20a3] [0x1c6d,0x20a3] from rfl))

private noncomputable def ins1c61 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c61
    (mov_r64_r64_effect_step 0x100001c61 0x49 0xc6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c64 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.pid at inv
      have v0 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 0 := e.writes
      rw [w14]
      exact v0) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c64 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c6d] [0x1c6d] from rfl))

private noncomputable def ins1c64 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c64
    (movsxd_r64_m32_effect_step_data 0x100001c64 0x48 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c68 from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr at slot
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 7) = q.wr.signExtend 64 ∧ (gpr t 14) = q.pid
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w14]
      exact ⟨by rw [slot],v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c68 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c6d] [0x1c6d] from rfl))

private noncomputable def ins1c68 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c68
    (mov_r32_imm32_effect_step 0x100001c68 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c6d from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.wr.signExtend 64 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v7,v14⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.wr.signExtend 64 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = 0x5 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7,w14]
      exact ⟨rfl,v7,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c6d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1c6d] [0x1c6d] from rfl))

private noncomputable def ins1c6f : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c6f
    (test_r64_r64_effect_step 0x100001c6f 0x4d 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c72 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c72 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7,0x1ff2] [0x1cc7,0x1ff2] from rfl))

private noncomputable def ins1c72 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c72
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c72) (jcc_rel32_effect_step 0x100001c72 8 0x371) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1fe9 else pcAt 0x1c78)) t
      split
      · exact True.intro
      · change (gpr s 14) = q.pid at inv
        have v14 := inv
        change (gpr t 14) = q.pid
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1fe9 else pcAt 0x1c78)) t) (frontier 0x1c72 s)
      cases branch : cond s 8
      · exact (show Included [0x1cc7] [0x1cc7,0x1ff2] from rfl)
      · exact (show Included [0x1ff2] [0x1cc7,0x1ff2] from rfl))

private noncomputable def ins1c78 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c78
    (xor_r32_r32_effect_step 0x100001c78 0xdb (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c7a from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c7a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1c7a : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c7a
    (lea_r64_effect_step 0x100001c7a 0x4c (by decide) 7 (.rip 0x3e6cf) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c81 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = 0x100040350 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c81 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1c81 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c81
    (lea_r64_effect_step 0x100001c81 0x4c (by decide) 4 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c85 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c85 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1c85 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c85
    (jmp_rel8_effect_step_data 0x100001c85 0x32 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cb9 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cb9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1c87 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c87
    (nop_m_effect_step 0x100001c87 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c90 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c90 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1c90 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c90
    (mov_r32_m32_low_effect_step_data 0x100001c90 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c93 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c93 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1c93 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c93
    (mov_m32_r32_low_effect_step_data 0x100001c93 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c96 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by simp [movM32R32LowEffect]) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by simp [movM32R32LowEffect]) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c96 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1c96 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c96
    (mov_m32_imm32_effect_step_data 0x100001c96 (.base 5 (.d8 0x84)) (by decide) (by decide) (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c9d from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by simp [movM32Imm32Effect]) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by simp [movM32Imm32Effect]) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c9d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1c9d : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1c9d
    (mov_r32_imm32_effect_step 0x100001c9d 0xbe (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ca2 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 6) = 1 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w6 : gpr t 6 = 0x1 := e.writes
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w6,w15,w14]
      exact ⟨rfl,v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ca2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1ca2 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ca2
    (mov_r32_imm32_effect_step 0x100001ca2 0xb8 (by decide) 0x1e)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ca7 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 1 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v6,v15,v14⟩ := inv
      change (gpr t 0) = 30 ∧ (gpr t 6) = 1 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = 0x1e := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w6,w15,w14]
      exact ⟨rfl,v6,v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ca7 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1ca7 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ca7
    (mov_r64_r64_effect_step 0x100001ca7 0x4c 0xe7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1caa from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v6,v15,v14⟩ := inv
      change (gpr t 0) = 30 ∧ (gpr t 6) = 1 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w6,w15,w14]
      exact ⟨v0,v6,v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1caa from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1caa : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1caa
    (mov_r64_imm32_effect_step 0x100001caa 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cb1 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v6,v15,v14⟩ := inv
      change (gpr t 0) = 30 ∧ (gpr t 6) = 1 ∧ (gpr t 2) = (-1) ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0xffffffffffffffff := e.writes
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w0,w6,w2,w15,w14]
      exact ⟨v0,v6,rfl,v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cb1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1] [0x1cb1] from rfl))

private noncomputable def ins1cb3 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cb3
    (xor_r32_r32_effect_step 0x100001cb3 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cb5 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cb5 from e.rip,decodePc _ (by decide)]
      change Included (if octet t 0 == 0 then [0x1cc7] else [0x1d0e]) [0x1cc7]
      have w : gpr t 0 = (dword s 0 ^^^ dword s 0).setWidth 64 := e.writes
      have v : octet t 0 = 0 := by rw [octet,w,BitVec.xor_self]; rfl
      rw [v]
      rfl)

private noncomputable def ins1cb5 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cb5
    (test_r8_r8_effect_step 0x100001cb5 0xc0 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cb7 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cb7 from e.rip,decodePc _ (by decide)]
      change Included (if cond t 5 then [0x1d0e] else [0x1cc7]) (if octet s 0 == 0 then [0x1cc7] else [0x1d0e])
      have fz : cond t 5 = !((octet s 0) == 0) := by
        have z : (CoreTransfer.status t).ZF = (((octet s 0) &&& (octet s 0)) == 0) := e.flags.2.2.2.1
        rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
      rw [fz]
      cases octet s 0 == 0 <;> rfl)

private noncomputable def ins1cb7 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cb7
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cb7) (jcc_rel8_effect_step 0x100001cb7 5 0x4c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1d05 else pcAt 0x1cb9)) t
      split
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 14) = q.pid
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w15,w14]
        exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1d05 else pcAt 0x1cb9)) t) (frontier 0x1cb7 s)
      cases branch : cond s 5
      · change Included [0x1cc7] (if cond s 5 then [0x1d0e] else [0x1cc7])
        rw [branch]
        rfl
      · change Included [0x1d0e] (if cond s 5 then [0x1d0e] else [0x1cc7])
        rw [branch]
        rfl)

private noncomputable def ins1cb9 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cb9
    (movsxd_r64_m32_effect_step_data 0x100001cb9 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cbd from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd at slot
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 7) = q.rd.signExtend 64 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 := e.writes
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w15,w14]
      exact ⟨by rw [slot],v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cbd from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cbd : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cbd
    (mov_r32_imm32_effect_step 0x100001cbd 0xba (by decide) 0x2000)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cc2 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v7,v15,v14⟩ := inv
      change (gpr t 7) = q.rd.signExtend 64 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 14) = q.pid
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x2000 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w7,w15,w2,w14]
      exact ⟨v7,v15,rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cc2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cc2 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cc2
    (mov_r64_r64_effect_step 0x100001cc2 0x4c 0xfe (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cc5 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v7,v15,v2,v14⟩ := inv
      change (gpr t 7) = q.rd.signExtend 64 ∧ (gpr t 6) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 15 := e.writes
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w7,w6,w2,w15,w14]
      exact ⟨v7,v15,v2,v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cc5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cc5 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cc5
    (xor_r32_r32_effect_step 0x100001cc5 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cc7 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v7,v6,v2,v15,v14⟩ := inv
      change (gpr t 0) = 0 ∧ (gpr t 7) = q.rd.signExtend 64 ∧ (gpr t 6) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = (dword s 0 ^^^ dword s 0).setWidth 64 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      rw [w0,w7,w6,w2,w15,w14]
      exact ⟨by rw [BitVec.xor_self]; rfl,v7,v6,v2,v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cc7 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cc9 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cc9
    (cmp_r64_imm8_effect_step 0x100001cc9 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ccd from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ccd from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cb1,0x1cc7,0x1d0e] [0x1cb1,0x1cc7,0x1d0e] from rfl))

private noncomputable def ins1ccd (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ccd
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ccd) (jcc_rel8_effect_step 0x100001ccd 4 0xc1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1c90 else pcAt 0x1ccf)) t
      split
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w15,w14]
        exact ⟨v15,v14⟩
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w15,w14]
        exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1c90 else pcAt 0x1ccf)) t) (frontier 0x1ccd s)
      cases branch : cond s 4
      · exact (show Included [0x1cc7,0x1d0e] [0x1cb1,0x1cc7,0x1d0e] from rfl)
      · exact (show Included [0x1cb1] [0x1cb1,0x1cc7,0x1d0e] from rfl))

private noncomputable def ins1ccf : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ccf
    (test_r64_r64_effect_step 0x100001ccf 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cd2 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cd2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7,0x1d0e] [0x1cc7,0x1d0e] from rfl))

private noncomputable def ins1cd2 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cd2
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cd2) (jcc_rel8_effect_step 0x100001cd2 14 0x2b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 14 then pcAt 0x1cff else pcAt 0x1cd4)) t
      split
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w15,w14]
        exact ⟨v15,v14⟩
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w15,w14]
        exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 14 then pcAt 0x1cff else pcAt 0x1cd4)) t) (frontier 0x1cd2 s)
      cases branch : cond s 14
      · exact (show Included [0x1cc7] [0x1cc7,0x1d0e] from rfl)
      · exact (show Included [0x1d0e] [0x1cc7,0x1d0e] from rfl))

private noncomputable def ins1cd4 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cd4
    (mov_r32_imm32_rex_effect_step 0x100001cd4 0x41 0xbd (by decide) (by decide) 0x3f80)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cda from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cda from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cda : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cda
    (sub_r64_r64_effect_step 0x100001cda 0x49 0xdd (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cdd from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 13,.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 13,.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cdd from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cdd : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cdd
    (cmp_r64_r64_effect_step 0x100001cdd 0x4c 0xe8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ce0 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ce0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1ce0 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ce0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100001ce0 2 0x4c (by decide) 0xe8 (by decide) c))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ce4 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ce4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1ce4 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ce4
    (lea_r64_effect_step 0x100001ce4 0x48 (by decide) 0 (.rip 0x40665) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ceb from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ceb from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1ceb : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1ceb
    (lea_r64_effect_step 0x100001ceb 0x48 (by decide) 7 (.sib 0 (some 3) 0 .none) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cef from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cef from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cef : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cef
    (mov_r64_r64_effect_step 0x100001cef 0x4c 0xfe (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cf2 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cf2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cf2 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cf2
    (mov_r64_r64_effect_step 0x100001cf2 0x4c 0xea (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cf5 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cf5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cf5 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cf5
    (call_rel32_effect_step_data 0x100001cf5 0xfffff1f6 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0xef0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0xef0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1cc7] from rfl))

private noncomputable def ins1cfa : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cfa
    (add_r64_r64_effect_step 0x100001cfa 0x4c 0xeb (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cfd from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cfd from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cfd (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cfd
    (jmp_rel8_effect_step_data 0x100001cfd 0xb4 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1cb3 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1cb3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1cc7] [0x1cc7] from rfl))

private noncomputable def ins1cff : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1cff
    (mov_r8_imm8_effect_step 0x100001cff 0xb0 (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d01 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d01 from e.rip,decodePc _ (by decide)]
      change Included (if octet t 0 == 0 then [0x1cc7] else [0x1d0e]) [0x1d0e]
      have w : gpr t 0 = mergeGPR 8 1 (gpr s 0) := e.writes
      have v : octet t 0 = 1 := by rw [octet,w,Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]
      rw [v]
      rfl)

private noncomputable def ins1d01 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d01
    (test_r8_r8_effect_step 0x100001d01 0xc0 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d03 from e.rip, decodePc _ (by decide)]
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w15,w14]
      exact ⟨v15,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d03 from e.rip,decodePc _ (by decide)]
      change Included (if cond t 4 then [0x1cc7] else [0x1d0e]) (if octet s 0 == 0 then [0x1cc7] else [0x1d0e])
      have fz : cond t 4 = ((octet s 0) == 0) := by
        have z : (CoreTransfer.status t).ZF = (((octet s 0) &&& (octet s 0)) == 0) := e.flags.2.2.2.1
        rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
      rw [fz]
      split <;> rfl)

private noncomputable def ins1d03 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d03
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d03) (jcc_rel8_effect_step 0x100001d03 4 0xb4) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1cb9 else pcAt 0x1d05)) t
      split
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w15,w14]
        exact ⟨v15,v14⟩
      · change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
        obtain ⟨v15,v14⟩ := inv
        change (gpr t 14) = q.pid
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1cb9 else pcAt 0x1d05)) t) (frontier 0x1d03 s)
      cases branch : cond s 4
      · change Included [0x1d0e] (if cond s 4 then [0x1cc7] else [0x1d0e])
        rw [branch]
        rfl
      · change Included [0x1cc7] (if cond s 4 then [0x1cc7] else [0x1d0e])
        rw [branch]
        rfl)

private noncomputable def ins1d05 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d05
    (movsxd_r64_m32_effect_step_data 0x100001d05 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d09 from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd at slot
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 7) = q.rd.signExtend 64 ∧ (gpr t 14) = q.pid
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w14]
      exact ⟨by rw [slot],v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d09 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d0e] [0x1d0e] from rfl))

private noncomputable def ins1d09 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d09
    (mov_r32_imm32_effect_step 0x100001d09 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d0e from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v7,v14⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.rd.signExtend 64 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = 0x5 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7,w14]
      exact ⟨rfl,v7,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d0e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d0e] [0x1d0e] from rfl))

private noncomputable def ins1d10 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d10
    (mov_m32_imm32_effect_step_data 0x100001d10 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d17 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by simp [movM32Imm32Effect]) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d17 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d17 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d17
    (lea_r64_effect_step 0x100001d17 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d1b from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d1b from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d1b : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d1b
    (nop_m_effect_step 0x100001d1b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d20 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d20 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d20 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d20
    (mov_r32_imm32_effect_step 0x100001d20 0xb8 (by decide) 0x18)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d25 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 0) = 24 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = 0x18 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w14]
      exact ⟨rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d25 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d25 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d25
    (mov_r64_r64_effect_step 0x100001d25 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d28 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 24 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v14⟩ := inv
      change (gpr t 0) = 24 ∧ (gpr t 7) = q.pid ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 14 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w7,w14]
      exact ⟨v0,v14,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d28 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d28 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d28
    (xor_r32_r32_effect_step 0x100001d28 0xd2 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d2a from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v7,v14⟩ := inv
      change (gpr t 0) = 24 ∧ (gpr t 7) = q.pid ∧ (gpr t 2) = 0 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = (dword s 2 ^^^ dword s 2).setWidth 64 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      rw [w0,w7,w2,w14]
      exact ⟨v0,v7,by rw [BitVec.xor_self]; rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d2a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d2a : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d2a
    (xor_r32_r32_rex_effect_step 0x100001d2a 0x45 0xd2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d2d from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 2) = 0 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v7,v2,v14⟩ := inv
      change (gpr t 0) = 24 ∧ (gpr t 7) = q.pid ∧ (gpr t 2) = 0 ∧ (gpr t 10) = 0 ∧ (gpr t 14) = q.pid
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 10,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 10,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 10,.flags,.rip]; decide) rfl
      have w10 : gpr t 10 = (dword s 10 ^^^ dword s 10).setWidth 64 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 10,.flags,.rip]; decide) rfl
      rw [w0,w7,w2,w10,w14]
      exact ⟨v0,v7,v2,by rw [BitVec.xor_self]; rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d2d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d2f : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d2f
    (cmp_r64_imm8_effect_step 0x100001d2f 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d33 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.pid at inv
      have v14 := inv
      change (gpr t 14) = q.pid
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d33 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d33 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d33
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d33) (jcc_rel8_effect_step 0x100001d33 4 0xeb) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1d20 else pcAt 0x1d35)) t
      split
      · change (gpr s 14) = q.pid at inv
        have v14 := inv
        change (gpr t 14) = q.pid
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1d20 else pcAt 0x1d35)) t) (frontier 0x1d33 s)
      cases branch : cond s 4
      · exact (show Included [] [0x1d2d] from rfl)
      · exact (show Included [0x1d2d] [0x1d2d] from rfl))

private noncomputable def ins1d35 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d35
    (cmp_r64_r64_effect_step 0x100001d35 0x4c 0xf0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d38 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d38 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d38 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d38
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d38) (jcc_rel32_effect_step 0x100001d38 5 0x2c2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x2000 else pcAt 0x1d3e)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x2000 else pcAt 0x1d3e)) t) (frontier 0x1d38 s)
      cases branch : cond s 5
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1d3e : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d3e
    (lea_r64_effect_step 0x100001d3e 0x4c (by decide) 7 (.rip 0xa2bb) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d45 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d45 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d45 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d45
    (lea_r64_effect_step 0x100001d45 0x48 (by decide) 6 (.rip 0x1355) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d4c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d4c from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d4c : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d4c
    (mov_r64_r64_effect_step 0x100001d4c 0x4c 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d4f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d4f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d4f (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d4f
    (call_rel32_effect_step_data 0x100001d4f 0xfffff43c (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d54 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d54
    (mov_r64_r64_effect_step 0x100001d54 0x4c 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d57 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d57 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d57 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d57
    (mov_r64_r64_effect_step 0x100001d57 0x4c 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d5a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d5a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d5a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d5a
    (call_rel32_effect_step_data 0x100001d5a 0xfffff5d1 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1330 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1330 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d5f : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d5f
    (test_m8_imm8_effect_step_data 0x100001d5f (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x7f)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d63 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d63 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d63 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d63
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d63) (jcc_rel32_effect_step 0x100001d63 4 0x2b3) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x201c else pcAt 0x1d69)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x201c else pcAt 0x1d69)) t) (frontier 0x1d63 s)
      cases branch : cond s 4
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1d69 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d69
    (lea_r64_effect_step 0x100001d69 0x48 (by decide) 7 (.rip 0xa290) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d70 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d70 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d70 : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d70
    (lea_r64_effect_step 0x100001d70 0x48 (by decide) 6 (.rip 0x12ce) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d77 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d77 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d77 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d77
    (call_rel32_effect_step_data 0x100001d77 0xfffff414 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d7c : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d7c
    (mov_r32_m32_low_effect_step_data 0x100001d7c 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d7f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d7f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d7f : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d7f
    (and_r32_imm8_effect_step 0x100001d7f 0xe0 0x7f (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d82 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d82 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d82 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1c35Found 0x1d82
    (jmp_rel32_effect_step_data 0x100001d82 0x2ac (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2033 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2033 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1d87 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d87
    (lea_r64_effect_step 0x100001d87 0x48 (by decide) 7 (.rip 0x2a342) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d8e from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 0x10002c0d0
      have w7 : gpr t 7 = 0x10002c0d0 := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d8e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d9a] [0x1d9a] from rfl))

private noncomputable def ins1d8e : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d8e
    (xor_r32_r32_rex_effect_step 0x100001d8e 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d91 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 at inv
      have v7 := inv
      change (gpr t 7) = 0x10002c0d0
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d91 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d9a] [0x1d9a] from rfl))

private noncomputable def ins1d91 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d91
    (mov_r32_imm32_effect_step 0x100001d91 0xb8 (by decide) 0x4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d96 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10002c0d0 at inv
      have v7 := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0
      have w0 : gpr t 0 = 0x4 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d96 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d9a] [0x1d9a] from rfl))

private noncomputable def ins1d96 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d96
    (xor_r32_r32_effect_step 0x100001d96 0xf6 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d98 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 at inv
      obtain ⟨v0,v7⟩ := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 6,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.flags,.rip]; decide) rfl
      have w6 : gpr t 6 = (dword s 6 ^^^ dword s 6).setWidth 64 := e.writes
      rw [w0,w7,w6]
      exact ⟨v0,v7,by rw [BitVec.xor_self]; rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d98 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d9a] [0x1d9a] from rfl))

private noncomputable def ins1d98 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d98
    (xor_r32_r32_effect_step 0x100001d98 0xd2 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d9a from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 at inv
      obtain ⟨v0,v7,v6⟩ := inv
      change (gpr t 0) = 4 ∧ (gpr t 7) = 0x10002c0d0 ∧ (gpr t 6) = 0 ∧ (gpr t 2) = 0
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = (dword s 2 ^^^ dword s 2).setWidth 64 := e.writes
      rw [w0,w7,w6,w2]
      exact ⟨v0,v7,v6,by rw [BitVec.xor_self]; rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d9a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1d9a] [0x1d9a] from rfl))

private noncomputable def ins1d9c : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d9c
    (mov_r64_r64_effect_step 0x100001d9c 0x49 0xc6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1d9f from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd at inv
      have v0 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 0 := e.writes
      rw [w14]
      exact v0) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1d9f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1d9f : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1d9f
    (test_r64_r64_effect_step 0x100001d9f 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1da2 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1da2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1da2 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1da2
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001da2) (jcc_rel32_effect_step 0x100001da2 8 0x11a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1ec2 else pcAt 0x1da8)) t
      split
      · exact True.intro
      · change (gpr s 14) = q.fd at inv
        have v14 := inv
        change (gpr t 14) = q.fd
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1ec2 else pcAt 0x1da8)) t) (frontier 0x1da2 s)
      cases branch : cond s 8
      · exact (show Included [0x1e07] [0x1e07] from rfl)
      · exact (show Included [] [0x1e07] from rfl))

private noncomputable def ins1da8 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1da8
    (xor_r32_r32_rex_effect_step 0x100001da8 0x45 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dab from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 8,.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dab from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1dab : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dab
    (lea_r64_effect_step 0x100001dab 0x4c (by decide) 4 (.rip 0x3e59e) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1db2 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w12 : gpr t 12 = 0x100040350 := e.writes
      rw [w14,w12]
      exact ⟨v14,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1db2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1db2 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1db2
    (jmp_rel8_effect_step_data 0x100001db2 0x46 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dfa from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dfa from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1db4 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1db4
    (nop_m_effect_step 0x100001db4 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dc0 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dc0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1dc8] [0x1dc8] from rfl))

private noncomputable def ins1dc0 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dc0
    (mov_r32_imm32_effect_step 0x100001dc0 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dc5 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w0 : gpr t 0 = 0x5 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w14,w12]
      exact ⟨rfl,v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dc5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1dc8] [0x1dc8] from rfl))

private noncomputable def ins1dc5 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dc5
    (mov_r64_r64_effect_step 0x100001dc5 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dc8 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 5 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v0,v14,v12⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.fd ∧ (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 14 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w7,w14,w12]
      exact ⟨v0,v14,v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dc8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1dc8] [0x1dc8] from rfl))

private noncomputable def ins1dca : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dca
    (lea_r64_effect_step 0x100001dca 0x48 (by decide) 7 (.rip 0xa22f) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dd1 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dd1 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1dd1 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dd1
    (mov_r64_r64_effect_step 0x100001dd1 0x4c 0xc3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dd4 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dd4 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1dd4 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dd4
    (call_rel32_effect_step_data 0x100001dd4 0xfffff237 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1010 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1010 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1dd9 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dd9
    (lea_r64_effect_step 0x100001dd9 0x48 (by decide) 7 (.rip 0x12ec) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1de0 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1de0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1de0 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1de0
    (mov_r64_r64_effect_step 0x100001de0 0x4c 0xee (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1de3 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1de3 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1de3 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1de3
    (call_rel32_effect_step_data 0x100001de3 0x488 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1de8 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1de8
    (mov_r64_r64_effect_step 0x100001de8 0x49 0xd8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1deb from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1deb from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1deb : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1deb
    (mov_r32_imm32_rex_effect_step 0x100001deb 0x41 0xbf (by decide) (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1df1 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1df1 from e.rip,decodePc _ (by decide)]
      change Included (if dword t 15 = 1 then [] else [0x1e07,0x1ee8]) []
      have w : gpr t 15 = 1 := e.writes
      have v : dword t 15 = 1 := by rw [dword,w]; rfl
      rw [v]
      rfl)

private noncomputable def ins1df1 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1df1
    (test_r32_r32_rex_effect_step 0x100001df1 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1df4 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1df4 from e.rip,decodePc _ (by decide)]
      change Included (if cond t 5 then (if dword t 15 = 1 then [] else [0x1ee8]) else [0x1e07]) (if dword s 15 = 1 then [] else [0x1e07,0x1ee8])
      have fz : cond t 5 = !((dword s 15) == 0) := by
        have z : (CoreTransfer.status t).ZF = (((dword s 15) &&& (dword s 15)) == 0) := e.flags.2.2.2.1
        rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
      have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have keep : dword t 15 = dword s 15 := by rw [dword,w15]; rfl
      rw [keep]
      rw [fz]
      by_cases h : dword s 15 = 1
      · rw [h]; rfl
      rw [ite_eq_right h]
      split <;> rfl)

private noncomputable def ins1df4 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1df4
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001df4) (jcc_rel32_effect_step 0x100001df4 5 0xdc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1ed6 else pcAt 0x1dfa)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
        obtain ⟨v14,v12⟩ := inv
        change (gpr t 14) = q.fd
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14
      · change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
        obtain ⟨v14,v12⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w12]
        exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1ed6 else pcAt 0x1dfa)) t) (frontier 0x1df4 s)
      cases branch : cond s 5
      · change Included [0x1e07] (if cond s 5 then (if dword s 15 = 1 then [] else [0x1ee8]) else [0x1e07])
        rw [branch]
        rfl
      · change Included (if dword t 15 = 1 then [] else [0x1ee8]) (if cond s 5 then (if dword s 15 = 1 then [] else [0x1ee8]) else [0x1e07])
        rw [branch]
        have w15 : gpr t 15 = gpr s 15 := e.agrees.agree (.reg 15) (by change _ ∉ [Component.rip]; decide) rfl
        have keep : dword t 15 = dword s 15 := by rw [dword,w15]; rfl
        rw [keep]
        by_cases h : dword s 15 = 1 <;> simp only [h,↓reduceIte] <;> rfl)

private noncomputable def ins1dfa : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dfa
    (mov_r32_imm32_effect_step 0x100001dfa 0xba (by decide) 0x2000)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1dff from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350 ∧ (gpr t 2) = 8192
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x2000 := e.writes
      rw [w14,w12,w2]
      exact ⟨v14,v12,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1dff from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1dff : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1dff
    (mov_r64_r64_effect_step 0x100001dff 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e02 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 ∧ (gpr s 2) = 8192 at inv
      obtain ⟨v14,v12,v2⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 12) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 14) = q.fd
      have w7 : gpr t 7 = gpr s 14 := e.writes
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w12,w2,w14]
      exact ⟨v14,v12,v2,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e02 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1e02 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e02
    (mov_r64_r64_effect_step 0x100001e02 0x4c 0xe6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e05 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 12) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd at inv
      obtain ⟨v7,v12,v2,v14⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 6) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 12 := e.writes
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w7,w6,w2,w14,w12]
      exact ⟨v7,v12,v2,v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e05 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1e05 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e05
    (xor_r32_r32_effect_step 0x100001e05 0xc0 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e07 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v7,v6,v2,v14,v12⟩ := inv
      change (gpr t 0) = 0 ∧ (gpr t 7) = q.fd ∧ (gpr t 6) = 0x100040350 ∧ (gpr t 2) = 8192 ∧ (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w0 : gpr t 0 = (dword s 0 ^^^ dword s 0).setWidth 64 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl
      rw [w0,w7,w6,w2,w14,w12]
      exact ⟨by rw [BitVec.xor_self]; rfl,v7,v6,v2,v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e07 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07] [0x1e07] from rfl))

private noncomputable def ins1e09 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e09
    (mov_r64_r64_effect_step 0x100001e09 0x49 0xc5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e0c from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e0c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1dc8,0x1e07,0x1ee8] [0x1dc8,0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e0c : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e0c
    (test_r64_r64_effect_step 0x100001e0c 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e0f from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e0f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1dc8,0x1e07,0x1ee8] [0x1dc8,0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e0f (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e0f
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e0f) (jcc_rel8_effect_step 0x100001e0f 8 0xaf) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x1dc0 else pcAt 0x1e11)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
        obtain ⟨v14,v12⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w12]
        exact ⟨v14,v12⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
        obtain ⟨v14,v12⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w12]
        exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x1dc0 else pcAt 0x1e11)) t) (frontier 0x1e0f s)
      cases branch : cond s 8
      · exact (show Included [0x1e07,0x1ee8] [0x1dc8,0x1e07,0x1ee8] from rfl)
      · exact (show Included [0x1dc8] [0x1dc8,0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e11 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e11
    (mov_r32_imm32_rex_effect_step 0x100001e11 0x41 0xbf (by decide) (by decide) 0x2)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e17 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e17 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e17 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e17
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e17) (jcc_rel8_effect_step 0x100001e17 4 0xd8) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1df1 else pcAt 0x1e19)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
        obtain ⟨v14,v12⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w12]
        exact ⟨v14,v12⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
        obtain ⟨v14,v12⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w12]
        exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1df1 else pcAt 0x1e19)) t) (frontier 0x1e17 s)
      cases branch : cond s 4
      · exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl)
      · change Included (if dword t 15 = 1 then [] else [0x1e07,0x1ee8]) [0x1e07,0x1ee8]
        split <;> rfl)

private noncomputable def ins1e19 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e19
    (mov_r64_r64_effect_step 0x100001e19 0x4c 0xe3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e1c from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 12 := e.writes
      rw [w14,w3]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e1c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e1c : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e1c
    (mov_r64_r64_effect_step 0x100001e1c 0x4d 0xec (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e1f from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e1f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e1f : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e1f
    (add_r64_r64_effect_step 0x100001e1f 0x4d 0xc4 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e22 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.flags,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 12,.flags,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e22 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e22 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e22
    (cmp_r64_imm32_effect_step 0x100001e22 0x49 0xfc 0x3fc1 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e29 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e29 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e29 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e29
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e29) (jcc_rel8_effect_step 0x100001e29 12 0x34) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 12 then pcAt 0x1e5f else pcAt 0x1e2b)) t
      split
      · change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
        obtain ⟨v14,v3⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w3]
        exact ⟨v14,v3⟩
      · change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
        obtain ⟨v14,v3⟩ := inv
        change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14,w3]
        exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 12 then pcAt 0x1e5f else pcAt 0x1e2b)) t) (frontier 0x1e29 s)
      cases branch : cond s 12
      · exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl)
      · exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e2b : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e2b
    (mov_r32_imm32_effect_step 0x100001e2b 0xba (by decide) 0x3fc0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e30 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e30 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e30 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e30
    (sub_r64_r64_effect_step 0x100001e30 0x4c 0xc2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e33 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.flags,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e33 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e33 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e33
    (lea_r64_effect_step 0x100001e33 0x4c (by decide) 5 (.rip 0xa1c6) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e3a from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e3a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e3a : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e3a
    (mov_r64_r64_effect_step 0x100001e3a 0x4c 0xef (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e3d from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e3d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e3d : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e3d
    (mov_r64_r64_effect_step 0x100001e3d 0x49 0xdc (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e40 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 3 := e.writes
      rw [w14,w12]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e40 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e40 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e40
    (mov_r64_r64_effect_step 0x100001e40 0x48 0xde (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e43 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e43 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e43 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e43
    (mov_r64_r64_effect_step 0x100001e43 0x4c 0xc3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e46 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e46 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e46 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e46
    (call_rel32_effect_step_data 0x100001e46 0xfffff2e5 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1130 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1130 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e4b : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e4b
    (mov_r64_r64_effect_step 0x100001e4b 0x4c 0xef (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e4e from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e4e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e4e : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e4e
    (lea_r64_effect_step 0x100001e4e 0x48 (by decide) 6 (.rip 0x144d) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e55 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e55 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e55 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e55
    (call_rel32_effect_step_data 0x100001e55 0xfffff336 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e5a : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e5a
    (mov_r64_r64_effect_step 0x100001e5a 0x49 0xd8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e5d from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e5d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e5d (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e5d
    (jmp_rel8_effect_step_data 0x100001e5d 0x92 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1df1 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1df1 from e.rip,decodePc _ (by decide)]
      change Included (if dword t 15 = 1 then [] else [0x1e07,0x1ee8]) [0x1e07,0x1ee8]
      split <;> rfl)

private noncomputable def ins1e5f : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e5f
    (lea_r64_effect_step 0x100001e5f 0x48 (by decide) 7 (.rip 0xa19a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e66 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e66 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e66 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e66
    (mov_r64_r64_effect_step 0x100001e66 0x48 0xde (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e69 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e69 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e69 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e69
    (mov_r64_r64_effect_step 0x100001e69 0x4c 0xea (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e6c from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e6c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e6c (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e6c
    (call_rel32_effect_step_data 0x100001e6c 0xfffff2bf (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1130 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1130 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e71 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e71
    (xor_r32_r32_rex_effect_step 0x100001e71 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e74 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e74 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e74 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e74
    (mov_r64_r64_effect_step 0x100001e74 0x4d 0xe0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e77 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      have w3 : gpr t 3 = gpr s 3 := e.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      rw [w14,w3]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e77 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e77 : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e77
    (mov_r64_r64_effect_step 0x100001e77 0x49 0xdc (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e7a from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 3 := e.writes
      rw [w14,w12]
      exact ⟨v14,v3⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e7a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1e07,0x1ee8] [0x1e07,0x1ee8] from rfl))

private noncomputable def ins1e7a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1d87Found 0x1e7a
    (jmp_rel32_effect_step_data 0x100001e7a 0xffffff72 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1df1 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.rip]; decide) rfl
      rw [w14,w12]
      exact ⟨v14,v12⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1df1 from e.rip,decodePc _ (by decide)]
      change Included (if dword t 15 = 1 then [] else [0x1e07,0x1ee8]) [0x1e07,0x1ee8]
      split <;> rfl)

private noncomputable def ins1e7f : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e7f
    (lea_r64_effect_step 0x100001e7f 0x48 (by decide) 7 (.rip 0x2e38a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e86 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e86 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1e86 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e86
    (call_rel32_effect_step_data 0x100001e86 0xfffff0e5 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0xf70 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0xf70 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x1f92] from rfl))

private noncomputable def ins1e8b : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e8b
    (lea_r64_effect_step 0x100001e8b 0x48 (by decide) 1 (.base 0 (.d8 0xfb)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e8f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e8f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1e8f : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e8f
    (cmp_r64_imm8_effect_step 0x100001e8f 0x48 0xf9 0xfc (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e93 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e93 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1e93 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e93
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e93) (jcc_rel8_effect_step 0x100001e93 2 0x1a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 2 then pcAt 0x1eaf else pcAt 0x1e95)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 2 then pcAt 0x1eaf else pcAt 0x1e95)) t) (frontier 0x1e93 s)
      cases branch : cond s 2
      · exact (show Included [0x1f92] [0x1f92] from rfl)
      · exact (show Included [] [0x1f92] from rfl))

private noncomputable def ins1e95 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e95
    (movzx_r32_m8_effect_step_data 0x100001e95 1 (.rip 0x2e374) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1e9c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1e9c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1e9c : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1e9c
    (cmp_r64_imm8_effect_step 0x100001e9c 0x48 0xf8 0x4 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ea0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ea0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1ea0 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ea0
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ea0) (jcc_rel32_effect_step 0x100001ea0 5 0xa6) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1f4c else pcAt 0x1ea6)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1f4c else pcAt 0x1ea6)) t) (frontier 0x1ea0 s)
      cases branch : cond s 5
      · exact (show Included [0x1f92] [0x1f92] from rfl)
      · exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1ea6 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ea6
    (cmp_r8_imm8_effect_step 0x100001ea6 0xf9 0x30 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ea9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ea9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1ea9 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ea9
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ea9) (jcc_rel32_effect_step 0x100001ea9 4 0x9d) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1f4c else pcAt 0x1eaf)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1f4c else pcAt 0x1eaf)) t) (frontier 0x1ea9 s)
      cases branch : cond s 4
      · exact (show Included [] [0x1f92] from rfl)
      · exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1eaf : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1eaf
    (lea_r64_effect_step 0x100001eaf 0x48 (by decide) 7 (.rip 0xa14a) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1eb6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1eb6 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1eb6 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1eb6
    (lea_r64_effect_step 0x100001eb6 0x48 (by decide) 6 (.rip 0x1345) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ebd from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ebd from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ebd (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ebd
    (jmp_rel32_effect_step_data 0x100001ebd 0xfffffae7 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19a9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19a9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ec2 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ec2
    (lea_r64_effect_step 0x100001ec2 0x48 (by decide) 7 (.rip 0x11a4) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ec9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ec9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ec9 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ec9
    (mov_r64_r64_effect_step 0x100001ec9 0x4c 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ecc from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ecc from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ecc (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ecc
    (call_rel32_effect_step_data 0x100001ecc 0x39f (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ed1 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ed1
    (jmp_rel32_effect_step_data 0x100001ed1 0x1af (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ed6 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ed6
    (cmp_r32_imm8_rex_effect_step 0x100001ed6 0x41 0xff 0x2 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1eda from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 14) = q.fd
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1eda from e.rip,decodePc _ (by decide)]
      change Included (if cond t 5 then [] else [0x1ee8]) (if dword s 15 = 1 then [] else [0x1ee8])
      have fz : cond t 5 = !((dword s 15) == (0x2#32)) := by
        have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x2#32) := sameFlags e.flags
        rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
      rw [fz]
      by_cases h : dword s 15 = 1
      · rw [h]; rfl
      rw [ite_eq_right h]
      split <;> rfl)

private noncomputable def ins1eda (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1eda
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001eda) (jcc_rel32_effect_step 0x100001eda 5 0x1a2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x2082 else pcAt 0x1ee0)) t
      split
      · exact True.intro
      · change (gpr s 14) = q.fd at inv
        have v14 := inv
        change (gpr t 14) = q.fd
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x2082 else pcAt 0x1ee0)) t) (frontier 0x1eda s)
      cases branch : cond s 5
      · change Included [0x1ee8] (if cond s 5 then [] else [0x1ee8])
        rw [branch]
        rfl
      · change Included [] (if cond s 5 then [] else [0x1ee8])
        rw [branch]
        rfl)

private noncomputable def ins1ee0 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ee0
    (mov_r32_imm32_effect_step 0x100001ee0 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ee5 from e.rip, decodePc _ (by decide)]
      change (gpr s 14) = q.fd at inv
      have v14 := inv
      change (gpr t 0) = 5 ∧ (gpr t 14) = q.fd
      have w0 : gpr t 0 = 0x5 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w14]
      exact ⟨rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ee5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1ee8] [0x1ee8] from rfl))

private noncomputable def ins1ee5 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ee5
    (mov_r64_r64_effect_step 0x100001ee5 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ee8 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 5 ∧ (gpr s 14) = q.fd at inv
      obtain ⟨v0,v14⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.fd
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 14 := e.writes
      rw [w0,w7]
      exact ⟨v0,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ee8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1ee8] [0x1ee8] from rfl))

private noncomputable def ins1eea : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1eea
    (mov_r32_imm32_rex_effect_step 0x100001eea 0x41 0xbf (by decide) (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ef0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ef0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ef0 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ef0
    (test_r64_r64_effect_step 0x100001ef0 0x4d 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ef3 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ef3 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ef3 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ef3
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ef3) (jcc_rel32_effect_step 0x100001ef3 5 0x18c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x2085 else pcAt 0x1ef9)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x2085 else pcAt 0x1ef9)) t) (frontier 0x1ef3 s)
      cases branch : cond s 5
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1ef9 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ef9
    (lea_r64_effect_step 0x100001ef9 0x48 (by decide) 7 (.rip 0xa100) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f00 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f00 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f00 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f00
    (lea_r64_effect_step 0x100001f00 0x48 (by decide) 6 (.rip 0x13f9) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f07 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f07 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f07 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f07
    (call_rel32_effect_step_data 0x100001f07 0xfffff284 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f0c (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f0c
    (jmp_rel32_effect_step_data 0x100001f0c 0x174 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f11 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f11
    (lea_r64_effect_step 0x100001f11 0x48 (by decide) 7 (.rip 0x1385) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f18 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f18 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f18 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f18
    (jmp_rel32_effect_step_data 0x100001f18 0x15d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f1d : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f1d
    (lea_r64_effect_step 0x100001f1d 0x48 (by decide) 7 (.rip 0x1177) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f24 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f24 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f24 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f24
    (mov_r64_r64_effect_step 0x100001f24 0x48 0xc6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f27 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f27 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f27 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f27
    (call_rel32_effect_step_data 0x100001f27 0x344 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f2c (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f2c
    (jmp_rel32_effect_step_data 0x100001f2c 0x154 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f31 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f31
    (lea_r64_effect_step 0x100001f31 0x48 (by decide) 7 (.rip 0x1135) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f38 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f38 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f38 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f38
    (mov_r64_r64_effect_step 0x100001f38 0x48 0xde (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f3b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f3b from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f3b (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f3b
    (jmp_rel32_effect_step_data 0x100001f3b 0x13d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f40 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f40
    (lea_r64_effect_step 0x100001f40 0x48 (by decide) 7 (.rip 0x1142) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f47 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f47 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f47 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f47
    (jmp_rel32_effect_step_data 0x100001f47 0x12e (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f4c : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f4c
    (xor_r32_r32_effect_step 0x100001f4c 0xd2 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f4e from e.rip, decodePc _ (by decide)]
      change (gpr t 2).toNat ≤ 511
      have w2 : gpr t 2 = (dword s 2 ^^^ dword s 2).setWidth 64 := e.writes
      rw [w2]
      exact by rw [BitVec.xor_self]; decide) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f4e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f4e : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f4e
    (test_r8_r8_effect_step 0x100001f4e 0xc9 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f50 from e.rip, decodePc _ (by decide)]
      change (gpr s 2).toNat ≤ 511 at inv
      have v2 := inv
      change (gpr t 2).toNat ≤ 511
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w2]
      exact v2) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f50 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f50 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f50
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f50) (jcc_rel8_effect_step 0x100001f50 4 0x34) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 4 then pcAt 0x1f86 else pcAt 0x1f52)) t
      split
      · change (gpr s 2).toNat ≤ 511 at inv
        have v2 := inv
        change (gpr t 2).toNat ≤ 511
        have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w2]
        exact v2
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 4 then pcAt 0x1f86 else pcAt 0x1f52)) t) (frontier 0x1f50 s)
      cases branch : cond s 4
      · exact (show Included [0x1f92] [0x1f92] from rfl)
      · exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f52 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f52
    (lea_r64_effect_step 0x100001f52 0x48 (by decide) 0 (.rip 0x2e2b8) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f59 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f59 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f59 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f59
    (nop_m_effect_step 0x100001f59 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f60 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f60 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f60 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f60
    (lea_r32_effect_step 0x100001f60 6 (.base 1 (.d8 0xc8)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f63 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f63 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f63 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f63
    (cmp_r8_imm8_rex_effect_step 0x100001f63 0x40 0xfe 0xf7 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f67 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f67 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f67 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f67
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f67) (jcc_rel32_effect_step 0x100001f67 6 0x9c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 6 then pcAt 0x2009 else pcAt 0x1f6d)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 6 then pcAt 0x2009 else pcAt 0x1f6d)) t) (frontier 0x1f67 s)
      cases branch : cond s 6
      · exact (show Included [0x1f92] [0x1f92] from rfl)
      · exact (show Included [] [0x1f92] from rfl))

private noncomputable def ins1f6d : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f6d
    (add_r8_imm8_effect_step 0x100001f6d 0xc1 0xd0 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f70 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f70 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f70 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f70
    (movzx_r32_r8_effect_step 0x100001f70 0xc9 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f73 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f73 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f73 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f73
    (lea_r32_effect_step 0x100001f73 2 (.sib 1 (some 2) 3 .none) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f76 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f76 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f76 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f76
    (movzx_r32_m8_effect_step_data 0x100001f76 1 (.base 0 .none) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f79 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f79 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f79 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f79
    (inc_r64_effect_step 0x100001f79 0x48 0xc0 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f7c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f7c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f7c : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f7c
    (test_r8_r8_effect_step 0x100001f7c 0xc9 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f7e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f7e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f7e (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f7e
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f7e) (jcc_rel8_effect_step 0x100001f7e 5 0xe0) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 5 then pcAt 0x1f60 else pcAt 0x1f80)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 5 then pcAt 0x1f60 else pcAt 0x1f80)) t) (frontier 0x1f7e s)
      cases branch : cond s 5
      · exact (show Included [0x1f92] [0x1f92] from rfl)
      · exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f80 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f80
    (and_r32_imm32_effect_step 0x100001f80 0xe2 0x1ff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f86 from e.rip, decodePc _ (by decide)]
      change (gpr t 2).toNat ≤ 511
      have w2 : gpr t 2 = (dword s 2 &&& 511).setWidth 64 := e.writes
      rw [w2]
      exact maskBound _) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f86 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f86 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f86
    (lea_r64_effect_step 0x100001f86 0x48 (by decide) 6 (.rip 0x2a143) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f8d from e.rip, decodePc _ (by decide)]
      change (gpr s 2).toNat ≤ 511 at inv
      have v2 := inv
      change (gpr t 6) = 0x10002c0d0 ∧ (gpr t 2).toNat ≤ 511
      have w6 : gpr t 6 = 0x10002c0d0 := e.writes
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w6,w2]
      exact ⟨rfl,v2⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f8d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f8d : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f8d
    (mov_r32_imm32_effect_step 0x100001f8d 0xbf (by decide) 0xa)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f92 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2).toNat ≤ 511 at inv
      obtain ⟨v6,v2⟩ := inv
      change (gpr t 7) = 10 ∧ (gpr t 6) = 0x10002c0d0 ∧ (gpr t 2).toNat ≤ 511
      have w7 : gpr t 7 = 0xa := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6,w2]
      exact ⟨rfl,v6,v2⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f92 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1f92] [0x1f92] from rfl))

private noncomputable def ins1f92 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f92
    (call_rel32_effect_step_data 0x100001f92 0x2b9 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 10 ∧ (gpr s 6) = 0x10002c0d0 ∧ (gpr s 2).toNat ≤ 511 at inv
      obtain ⟨v7,v6,v2⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .chmod v7 v6 v2) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x1f92] = [0x1f92] ∧ Included [0x225d] [0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins1f97 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f97
    (test_r64_r64_effect_step 0x100001f97 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1f9a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1f9a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1f9a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1f9a
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f9a) (jcc_rel32_effect_step 0x100001f9a 8 0xd3) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x2073 else pcAt 0x1fa0)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x2073 else pcAt 0x1fa0)) t) (frontier 0x1f9a s)
      cases branch : cond s 8
      · exact (show Included [] [] from rfl)
      · exact (show Included [] [] from rfl))

private noncomputable def ins1fa0 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fa0
    (lea_r64_effect_step 0x100001fa0 0x48 (by decide) 3 (.rip 0xa059) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fa7 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fa7 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fa7 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fa7
    (lea_r64_effect_step 0x100001fa7 0x48 (by decide) 6 (.rip 0x1104) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fae from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fae from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fae : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fae
    (mov_r64_r64_effect_step 0x100001fae 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fb1 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fb1 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fb1 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fb1
    (call_rel32_effect_step_data 0x100001fb1 0xfffff1da (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fb6 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fb6
    (lea_r64_effect_step 0x100001fb6 0x48 (by decide) 6 (.rip 0x2a113) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fbd from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fbd from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fbd : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fbd
    (mov_r64_r64_effect_step 0x100001fbd 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fc0 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fc0 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fc0 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fc0
    (call_rel32_effect_step_data 0x100001fc0 0xfffff1cb (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fc5 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fc5
    (lea_r64_effect_step 0x100001fc5 0x48 (by decide) 6 (.rip 0x106f) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fcc from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fcc from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fcc : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fcc
    (mov_r64_r64_effect_step 0x100001fcc 0x48 0xdf (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fcf from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fcf from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fcf (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fcf
    (call_rel32_effect_step_data 0x100001fcf 0xfffff1bc (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fd4 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fd4
    (lea_r64_effect_step 0x100001fd4 0x48 (by decide) 6 (.rip 0x2e235) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fdb from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fdb from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fdb (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fdb
    (jmp_rel32_effect_step_data 0x100001fdb 0xfffffc42 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1c22 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1c22 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fe0 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fe0
    (lea_r64_effect_step 0x100001fe0 0x48 (by decide) 7 (.rip 0x10a9) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fe7 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fe7 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fe7 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fe7
    (jmp_rel8_effect_step_data 0x100001fe7 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ffb from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ffb from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1fe9 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fe9
    (movsxd_r64_m32_effect_step_data 0x100001fe9 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1fed from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd at slot
      change (gpr t 7) = q.rd.signExtend 64
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 := e.writes
      rw [w7]
      exact by rw [slot]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1fed from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1ff2] [0x1ff2] from rfl))

private noncomputable def ins1fed : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1fed
    (mov_r32_imm32_effect_step 0x100001fed 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ff2 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.rd.signExtend 64 at inv
      have v7 := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.rd.signExtend 64
      have w0 : gpr t 0 = 0x5 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ff2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x1ff2] [0x1ff2] from rfl))

private noncomputable def ins1ff4 : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ff4
    (lea_r64_effect_step 0x100001ff4 0x48 (by decide) 7 (.rip 0x12e8) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ffb from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ffb from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ffb : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ffb
    (mov_r64_r64_effect_step 0x100001ffb 0x4c 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1ffe from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1ffe from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins1ffe (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body1e7fFound 0x1ffe
    (jmp_rel8_effect_step_data 0x100001ffe 0x7d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2000 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2000
    (lea_r64_effect_step 0x100002000 0x48 (by decide) 7 (.rip 0x1198) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2007 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2007 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2007 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2007
    (jmp_rel8_effect_step_data 0x100002007 0x71 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2009 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2009
    (lea_r64_effect_step 0x100002009 0x48 (by decide) 7 (.rip 0x9ff0) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2010 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2010 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2010 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2010
    (lea_r64_effect_step 0x100002010 0x48 (by decide) 6 (.rip 0x1152) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2017 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2017 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2017 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2017
    (jmp_rel32_effect_step_data 0x100002017 0xfffff98d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x19a9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x19a9 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins201c : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x201c
    (lea_r64_effect_step 0x10000201c 0x48 (by decide) 7 (.rip 0x9fdd) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2023 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2023 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2023 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2023
    (lea_r64_effect_step 0x100002023 0x48 (by decide) 6 (.rip 0x125e) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x202a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x202a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins202a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x202a
    (call_rel32_effect_step_data 0x10000202a 0xfffff161 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins202f : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x202f
    (movzx_r32_m8_effect_step_data 0x10000202f 0 (.base 5 (.d8 0x81)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2033 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2033 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2033 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2033
    (mov_r32_r32_effect_step 0x100002033 0xc6 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2035 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2035 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2035 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2035
    (lea_r64_effect_step 0x100002035 0x4c (by decide) 6 (.rip 0x9fc4) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x203c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x203c from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins203c : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x203c
    (mov_r64_r64_effect_step 0x10000203c 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x203f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x203f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins203f (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x203f
    (call_rel32_effect_step_data 0x10000203f 0xfffff2ec (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1330 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1330 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2044 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2044
    (lea_r64_effect_step 0x100002044 0x48 (by decide) 6 (.rip 0x1131) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x204b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x204b from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins204b : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x204b
    (mov_r64_r64_effect_step 0x10000204b 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x204e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x204e from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins204e (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x204e
    (call_rel32_effect_step_data 0x10000204e 0xfffff13d (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2053 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2053
    (lea_r64_effect_step 0x100002053 0x48 (by decide) 6 (.rip 0x402f6) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x205a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x205a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins205a : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x205a
    (mov_r64_r64_effect_step 0x10000205a 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x205d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x205d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins205d : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x205d
    (mov_r64_r64_effect_step 0x10000205d 0x48 0xda (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2060 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2060 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2060 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2060
    (call_rel32_effect_step_data 0x100002060 0xfffff0cb (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1130 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1130 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2065 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2065
    (xor_r32_r32_rex_effect_step 0x100002065 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2068 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2068 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2068 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2068
    (cmp_m16_imm8_effect_step_data 0x100002068 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x206d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x206d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins206d : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x206d
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000206d 4 0x41 (by decide) 0xc7 (by decide) c))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2071 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2071 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2071 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2071
    (jmp_rel8_effect_step_data 0x100002071 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2073 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2073
    (lea_r64_effect_step 0x100002073 0x48 (by decide) 7 (.rip 0xf86) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins207a : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x207a
    (mov_r64_r64_effect_step 0x10000207a 0x48 0xc6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x207d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x207d from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins207d (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x207d
    (call_rel32_effect_step_data 0x10000207d 0x1ee (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2270 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2270 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2082 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2082
    (xor_r32_r32_rex_effect_step 0x100002082 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2085 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2085 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2085 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2085
    (mov_r32_r32_rex_effect_step 0x100002085 0x44 0xf8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2088 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2088 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2088 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2088
    (add_r64_imm32_effect_step 0x100002088 0x48 0xc4 0x98 (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x208f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x208f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins208f : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x208f
    (pop_r64_effect_step_data 0x10000208f 0x5b (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2090 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2090 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2090 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2090
    (pop_r64_rex_effect_step_data 0x100002090 0x41 0x5c (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2092 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2092 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2092 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2092
    (pop_r64_rex_effect_step_data 0x100002092 0x41 0x5d (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2094 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2094 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2094 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2094
    (pop_r64_rex_effect_step_data 0x100002094 0x41 0x5e (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2096 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2096 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2096 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2096
    (pop_r64_rex_effect_step_data 0x100002096 0x41 0x5f (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2098 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2098 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2098 : Certificate σ :=
  certifyAt (σ := σ) body2000Found 0x2098
    (pop_r64_effect_step_data 0x100002098 0x5d (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2099 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2099 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins209a : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x209a
    (movsxd_r64_m32_effect_step_data 0x10000209a 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x209e from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x30#64)) 32) = q.rd at slot
      change (gpr t 7) = q.rd.signExtend 64
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 := e.writes
      rw [w7]
      exact by rw [slot]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x209e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20a3] [0x20a3] from rfl))

private noncomputable def ins209e : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x209e
    (mov_r32_imm32_effect_step 0x10000209e 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20a3 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.rd.signExtend 64 at inv
      have v7 := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.rd.signExtend 64
      have w0 : gpr t 0 = 0x5 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20a3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20a3] [0x20a3] from rfl))

private noncomputable def ins20a5 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20a5
    (movsxd_r64_m32_effect_step_data 0x1000020a5 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20a9 from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr at slot
      change (gpr t 6) = q.wr.signExtend 64
      have w6 : gpr t 6 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64 := e.writes
      rw [w6]
      exact by rw [slot]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20a9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20b3] [0x20b3] from rfl))

private noncomputable def ins20a9 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20a9
    (mov_r32_imm32_effect_step 0x1000020a9 0xbf (by decide) 0x1c)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20ae from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = q.wr.signExtend 64 at inv
      have v6 := inv
      change (gpr t 7) = 28 ∧ (gpr t 6) = q.wr.signExtend 64
      have w7 : gpr t 7 = 0x1c := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6]
      exact ⟨rfl,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20ae from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20b3] [0x20b3] from rfl))

private noncomputable def ins20ae : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20ae
    (mov_r32_imm32_effect_step 0x1000020ae 0xba (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20b3 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64 at inv
      obtain ⟨v7,v6⟩ := inv
      change (gpr t 7) = 28 ∧ (gpr t 6) = q.wr.signExtend 64 ∧ (gpr t 2) = 1
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x1 := e.writes
      rw [w7,w6,w2]
      exact ⟨v7,v6,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20b3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20b3] [0x20b3] from rfl))

private noncomputable def ins20b3 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20b3
    (call_rel32_effect_step_data 0x1000020b3 0x198 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64 ∧ (gpr s 2) = 1 at inv
      obtain ⟨v7,v6,v2⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .dup v7 v6 (.inl v2)) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x20b3] = [0x20b3] ∧ Included [0x225d] [0x20cb,0x20df,0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins20b8 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20b8
    (test_r64_r64_effect_step 0x1000020b8 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20bb from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20bb from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20cb,0x20df] [0x20cb,0x20df] from rfl))

private noncomputable def ins20bb (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20bb
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020bb) (jcc_rel8_effect_step 0x1000020bb 8 0x18) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x20d5 else pcAt 0x20bd)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x20d5 else pcAt 0x20bd)) t) (frontier 0x20bb s)
      cases branch : cond s 8
      · exact (show Included [0x20cb] [0x20cb,0x20df] from rfl)
      · exact (show Included [0x20df] [0x20cb,0x20df] from rfl))

private noncomputable def ins20bd : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20bd
    (movsxd_r64_m32_effect_step_data 0x1000020bd 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20c1 from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr at slot
      change (gpr t 6) = q.wr.signExtend 64
      have w6 : gpr t 6 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64 := e.writes
      rw [w6]
      exact by rw [slot]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20c1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20cb] [0x20cb] from rfl))

private noncomputable def ins20c1 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20c1
    (mov_r32_imm32_effect_step 0x1000020c1 0xbf (by decide) 0x1c)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20c6 from e.rip, decodePc _ (by decide)]
      change (gpr s 6) = q.wr.signExtend 64 at inv
      have v6 := inv
      change (gpr t 7) = 28 ∧ (gpr t 6) = q.wr.signExtend 64
      have w7 : gpr t 7 = 0x1c := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w6]
      exact ⟨rfl,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20c6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20cb] [0x20cb] from rfl))

private noncomputable def ins20c6 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20c6
    (mov_r32_imm32_effect_step 0x1000020c6 0xba (by decide) 0x2)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20cb from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64 at inv
      obtain ⟨v7,v6⟩ := inv
      change (gpr t 7) = 28 ∧ (gpr t 6) = q.wr.signExtend 64 ∧ (gpr t 2) = 2
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w2 : gpr t 2 = 0x2 := e.writes
      rw [w7,w6,w2]
      exact ⟨v7,v6,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20cb from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20cb] [0x20cb] from rfl))

private noncomputable def ins20cb (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20cb
    (call_rel32_effect_step_data 0x1000020cb 0x180 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 28 ∧ (gpr s 6) = q.wr.signExtend 64 ∧ (gpr s 2) = 2 at inv
      obtain ⟨v7,v6,v2⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .dup v7 v6 (.inr v2)) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x20cb] = [0x20cb] ∧ Included [0x225d] [0x20df,0x20f0,0x2141,0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins20d0 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20d0
    (test_r64_r64_effect_step 0x1000020d0 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20d3 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20d3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20df,0x20f0,0x2141] [0x20df,0x20f0,0x2141] from rfl))

private noncomputable def ins20d3 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20d3
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020d3) (jcc_rel8_effect_step 0x1000020d3 9 0xe) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 9 then pcAt 0x20e3 else pcAt 0x20d5)) t
      split
      · exact True.intro
      · exact True.intro) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 9 then pcAt 0x20e3 else pcAt 0x20d5)) t) (frontier 0x20d3 s)
      cases branch : cond s 9
      · exact (show Included [0x20df] [0x20df,0x20f0,0x2141] from rfl)
      · exact (show Included [0x20f0,0x2141] [0x20df,0x20f0,0x2141] from rfl))

private noncomputable def ins20d5 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20d5
    (mov_r32_imm32_effect_step 0x1000020d5 0xbf (by decide) 0x7e)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20da from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 126
      have w7 : gpr t 7 = 0x7e := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20da from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20df] [0x20df] from rfl))

private noncomputable def ins20da : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20da
    (mov_r32_imm32_effect_step 0x1000020da 0xb8 (by decide) 0x19)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20df from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 126 at inv
      have v7 := inv
      change (gpr t 0) = 25 ∧ (gpr t 7) = 126
      have w0 : gpr t 0 = 0x19 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20df from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20df] [0x20df] from rfl))

private noncomputable def ins20e3 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20e3
    (mov_r32_m32_low_effect_step_data 0x1000020e3 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20e6 from e.rip, decodePc _ (by decide)]
      change (memLoad s.external (gpr s 5 + (-0x2c#64)) 32) = q.wr at slot
      change (gpr t 7) = q.wr.setWidth 64
      have w7 : gpr t 7 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).setWidth 64 := e.writes
      rw [w7]
      exact by rw [slot]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20e6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20f0,0x2141] [0x20f0,0x2141] from rfl))

private noncomputable def ins20e6 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20e6
    (cmp_r32_imm8_effect_step 0x1000020e6 0xff 0x3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20e9 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.wr.setWidth 64 at inv
      have v7 := inv
      change (gpr t 7) = q.wr.setWidth 64
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20e9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20f0,0x2141] [0x20f0,0x2141] from rfl))

private noncomputable def ins20e9 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20e9
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020e9) (jcc_rel8_effect_step 0x1000020e9 12 0x7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 12 then pcAt 0x20f2 else pcAt 0x20eb)) t
      split
      · exact True.intro
      · change (gpr s 7) = q.wr.setWidth 64 at inv
        have v7 := inv
        change (gpr t 7) = q.wr.setWidth 64
        have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w7]
        exact v7) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 12 then pcAt 0x20f2 else pcAt 0x20eb)) t) (frontier 0x20e9 s)
      cases branch : cond s 12
      · exact (show Included [0x20f0] [0x20f0,0x2141] from rfl)
      · exact (show Included [0x2141] [0x20f0,0x2141] from rfl))

private noncomputable def ins20eb : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20eb
    (mov_r32_imm32_effect_step 0x1000020eb 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20f0 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.wr.setWidth 64 at inv
      have v7 := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.wr.setWidth 64
      have w0 : gpr t 0 = 0x5 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20f0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x20f0] [0x20f0] from rfl))

private noncomputable def ins20f2 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20f2
    (mov_r64_m64_effect_step_data 0x1000020f2 0x48 (by decide) 0 (.rip 0x9fb7) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x20f9 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x20f9 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins20f9 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x20f9
    (mov_m64_r64_effect_step_data 0x1000020f9 0x48 (by decide) 0 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2100 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2100 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins2100 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2100
    (mov_r64_m64_effect_step_data 0x100002100 0x48 (by decide) 0 (.rip 0x9fa1) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2107 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2107 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins2107 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2107
    (mov_m64_r64_effect_step_data 0x100002107 0x48 (by decide) 0 (.base 5 (.d32 0xffffff48)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x210e from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x210e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins210e : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x210e
    (mov_r64_m64_effect_step_data 0x10000210e 0x48 (by decide) 0 (.rip 0x9f8b) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2115 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2115 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins2115 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2115
    (mov_m64_r64_effect_step_data 0x100002115 0x48 (by decide) 0 (.base 5 (.d32 0xffffff40)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x211c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x211c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins211c : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x211c
    (mov_m64_imm32_effect_step_data 0x10000211c 0x48 (by decide) (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2127 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2127 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins2127 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2127
    (lea_r64_effect_step 0x100002127 0x48 (by decide) 7 (.rip 0x1051) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x212e from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 0x10000317f
      have w7 : gpr t 7 = 0x10000317f := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x212e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins212e : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x212e
    (lea_r64_effect_step 0x10000212e 0x48 (by decide) 6 (.base 5 (.d32 0xffffff40)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2135 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10000317f at inv
      have v7 := inv
      change (gpr t 7) = 0x10000317f
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2135 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins2135 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2135
    (lea_r64_effect_step 0x100002135 0x48 (by decide) 2 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x213c from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10000317f at inv
      have v7 := inv
      change (gpr t 7) = 0x10000317f
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x213c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins213c : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x213c
    (mov_r32_imm32_effect_step 0x10000213c 0xb8 (by decide) 0x17)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2141 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 0x10000317f at inv
      have v7 := inv
      change (gpr t 0) = 23 ∧ (gpr t 7) = 0x10000317f
      have w0 : gpr t 0 = 0x17 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2141 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2141] [0x2141] from rfl))

private noncomputable def ins2143 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2143
    (mov_r64_r64_effect_step 0x100002143 0x48 0xc3 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2146 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2146 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2146 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2146
    (lea_r64_effect_step 0x100002146 0x48 (by decide) 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x214a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x214a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins214a : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x214a
    (mov_m64_r64_effect_step_data 0x10000214a 0x48 (by decide) 0 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2151 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2151 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2151 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2151
    (mov_m64_imm32_effect_step_data 0x100002151 0x48 (by decide) (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x215c from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x215c from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins215c : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x215c
    (mov_m64_imm32_effect_step_data 0x10000215c 0x48 (by decide) (.base 5 (.d32 0xffffff68)) (by decide) (by decide) (by decide) 0x40)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2167 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2167 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2167 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2167
    (mov_m32_imm32_effect_step_data 0x100002167 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide) 0x0)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2171 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2171 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2171 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2171
    (lea_r64_effect_step 0x100002171 0x48 (by decide) 6 (.rip 0x113b) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2178 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2178 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2178 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2178
    (lea_r64_effect_step 0x100002178 0x4c (by decide) 6 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x217f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x217f from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins217f : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x217f
    (mov_r64_r64_effect_step 0x10000217f 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2182 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2182 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2182 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2182
    (call_rel32_effect_step_data 0x100002182 0xfffff009 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1190 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1190 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x21b2] from rfl))

private noncomputable def ins2187 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2187
    (mov_r64_r64_effect_step 0x100002187 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x218a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x218a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins218a : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x218a
    (mov_r64_r64_effect_step 0x10000218a 0x48 0xde (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x218d from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x218d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins218d (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x218d
    (call_rel32_effect_step_data 0x10000218d 0xfffff19e (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1330 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1330 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x21b2] from rfl))

private noncomputable def ins2192 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2192
    (mov_r64_r64_effect_step 0x100002192 0x4c 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2195 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2195 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins2195 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x2195
    (mov_r32_imm32_effect_step 0x100002195 0xbe (by decide) 0xa)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x219a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x219a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins219a (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x219a
    (call_rel32_effect_step_data 0x10000219a 0xfffff071 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1210 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1210 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [0x21b2] from rfl))

private noncomputable def ins219f : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x219f
    (mov_r64_m64_effect_step_data 0x10000219f 0x48 (by decide) 6 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21a6 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21a6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins21a6 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x21a6
    (mov_r64_m64_effect_step_data 0x1000021a6 0x48 (by decide) 2 (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21ad from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21ad from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins21ad : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x21ad
    (mov_r32_imm32_effect_step 0x1000021ad 0xbf (by decide) 0x1)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21b2 from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 1
      have w7 : gpr t 7 = 0x1 := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21b2 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21b2] [0x21b2] from rfl))

private noncomputable def ins21b2 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x21b2
    (call_rel32_effect_step_data 0x1000021b2 0xffffee79 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1030 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 1 at inv
      have v7 := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      rw [w7]
      exact .inr v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1030 from e.rip,decodePc _ (by decide)]
      exact (show [0x21b2] = [0x21b2] ∧ Included [0x1072] [0x1072,0x21c1] from ⟨rfl,rfl⟩))

private noncomputable def ins21b7 : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x21b7
    (mov_r32_imm32_effect_step 0x1000021b7 0xbf (by decide) 0x7f)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21bc from e.rip, decodePc _ (by decide)]
      change (gpr t 7) = 127
      have w7 : gpr t 7 = 0x7f := e.writes
      rw [w7]) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21bc from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21c1] [0x21c1] from rfl))

private noncomputable def ins21bc : Certificate σ :=
  certifyAt (σ := σ) body209aFound 0x21bc
    (mov_r32_imm32_effect_step 0x1000021bc 0xb8 (by decide) 0x19)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21c1 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 127 at inv
      have v7 := inv
      change (gpr t 0) = 25 ∧ (gpr t 7) = 127
      have w0 : gpr t 0 = 0x19 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨rfl,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21c1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21c1] [0x21c1] from rfl))

private noncomputable def ins21d0 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21d0
    (push_r64_effect_step_data 0x1000021d0 0x55 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21d1 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21d1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21d1 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21d1
    (mov_r64_r64_effect_step 0x1000021d1 0x48 0xe5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21d4 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21d4 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21d4 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21d4
    (push_r64_rex_effect_step_data 0x1000021d4 0x41 0x57 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21d6 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21d6 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21d6 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21d6
    (push_r64_rex_effect_step_data 0x1000021d6 0x41 0x56 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21d8 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21d8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21d8 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21d8
    (push_r64_rex_effect_step_data 0x1000021d8 0x41 0x54 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21da from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21da from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21da : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21da
    (push_r64_effect_step_data 0x1000021da 0x53 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21db from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21db from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21db : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21db
    (mov_r64_r64_effect_step 0x1000021db 0x49 0xc8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21de from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21de from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21de : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21de
    (mov_r64_r64_effect_step 0x1000021de 0x49 0xd1 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21e1 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 9,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21e1 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21e1 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21e1
    (mov_r32_r32_effect_step 0x1000021e1 0xf3 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21e3 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
      rw [w7]
      exact v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21e3 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21e3 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21e3
    (mov_r32_imm32_effect_step 0x1000021e3 0xbe (by decide) 0x241)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21e8 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) at inv
      have v7 := inv
      change PinnedPath (gpr t 7) ∧ (gpr t 6) = 0x241
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = 0x241 := e.writes
      rw [w7,w6]
      exact ⟨v7,rfl⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21e8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21e8 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21e8
    (mov_r32_imm32_effect_step 0x1000021e8 0xb8 (by decide) 0x4)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21ed from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241 at inv
      obtain ⟨v7,v6⟩ := inv
      change (gpr t 0) = 4 ∧ PinnedPath (gpr t 7) ∧ (gpr t 6) = 0x241
      have w0 : gpr t 0 = 0x4 := e.writes
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w7,w6]
      exact ⟨rfl,v7,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21ed from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21ed : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21ed
    (mov_r64_r64_effect_step 0x1000021ed 0x48 0xda (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21f0 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 4 ∧ PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241 at inv
      obtain ⟨v0,v7,v6⟩ := inv
      change (gpr t 0) = 4 ∧ PinnedPath (gpr t 7) ∧ (gpr t 6) = 0x241
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w0,w7,w6]
      exact ⟨v0,v7,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21f0 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x21f0] [0x21f0] from rfl))

private noncomputable def ins21f2 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21f2
    (xor_r32_r32_rex_effect_step 0x1000021f2 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21f5 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd ∧ PinnedPath (gpr s 7) at inv
      obtain ⟨v0,v7⟩ := inv
      change (gpr t 0) = q.fd ∧ PinnedPath (gpr t 7)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨v0,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21f5 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins21f5 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21f5
    (test_r64_r64_effect_step 0x1000021f5 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21f8 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd ∧ PinnedPath (gpr s 7) at inv
      obtain ⟨v0,v7⟩ := inv
      change (gpr t 0) = q.fd ∧ PinnedPath (gpr t 7)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w0,w7]
      exact ⟨v0,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21f8 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins21f8 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21f8
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000021f8) (jcc_rel8_effect_step 0x1000021f8 8 0x45) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x223f else pcAt 0x21fa)) t
      split
      · exact True.intro
      · change (gpr s 0) = q.fd ∧ PinnedPath (gpr s 7) at inv
        obtain ⟨v0,v7⟩ := inv
        change (gpr t 0) = q.fd ∧ PinnedPath (gpr t 7)
        have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.rip]; decide) rfl
        have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w0,w7]
        exact ⟨v0,v7⟩) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x223f else pcAt 0x21fa)) t) (frontier 0x21f8 s)
      cases branch : cond s 8
      · exact (show Included [0x2209] [0x2209] from rfl)
      · exact (show Included [] [0x2209] from rfl))

private noncomputable def ins21fa : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21fa
    (mov_r64_r64_effect_step 0x1000021fa 0x49 0xfe (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x21fd from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd ∧ PinnedPath (gpr s 7) at inv
      obtain ⟨v0,v7⟩ := inv
      change (gpr t 0) = q.fd ∧ PinnedPath (gpr t 14)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 7 := e.writes
      rw [w0,w14]
      exact ⟨v0,v7⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x21fd from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins21fd : Certificate σ :=
  certifyAt (σ := σ) installFound 0x21fd
    (mov_r64_r64_effect_step 0x1000021fd 0x49 0xc4 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2200 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v0,v14⟩ := inv
      change (gpr t 0) = q.fd ∧ (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 0 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      rw [w0,w12,w14]
      exact ⟨v0,v0,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2200 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins2200 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2200
    (mov_r64_r64_effect_step 0x100002200 0x48 0xc7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2203 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v0,v12,v14⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      have w7 : gpr t 7 = gpr s 0 := e.writes
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w12,w14]
      exact ⟨v0,v12,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2203 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins2203 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2203
    (mov_r64_r64_effect_step 0x100002203 0x4c 0xce (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2206 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v7,v12,v14⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      rw [w7,w12,w14]
      exact ⟨v7,v12,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2206 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins2206 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2206
    (mov_r64_r64_effect_step 0x100002206 0x4c 0xc2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2209 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v7,v12,v14⟩ := inv
      change (gpr t 7) = q.fd ∧ (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w7,w12,w14]
      exact ⟨v7,v12,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2209 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2209] [0x2209] from rfl))

private noncomputable def ins2209 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2209
    (call_rel32_effect_step_data 0x100002209 0xffffee22 (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x1030 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v7,v12,v14⟩ := inv
      change Sink q (gpr t 7)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      rw [w7]
      exact .inl v7) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x1030 from e.rip,decodePc _ (by decide)]
      exact (show [0x2209] = [0x2209] ∧ Included [0x1072] [0x1072,0x2219] from ⟨rfl,rfl⟩))

private noncomputable def ins220e : Certificate σ :=
  certifyAt (σ := σ) installFound 0x220e
    (mov_r64_r64_effect_step 0x10000220e 0x48 0xc2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2211 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v12,v14⟩ := inv
      change (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w12,w14]
      exact ⟨v12,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2211 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2219] [0x2219] from rfl))

private noncomputable def ins2211 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2211
    (mov_r32_imm32_effect_step 0x100002211 0xb8 (by decide) 0x5)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2216 from e.rip, decodePc _ (by decide)]
      change (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v12,v14⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      have w0 : gpr t 0 = 0x5 := e.writes
      have w12 : gpr t 12 = gpr s 12 := e.agrees.agree (.reg 12) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w12,w14]
      exact ⟨rfl,v12,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2216 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2219] [0x2219] from rfl))

private noncomputable def ins2216 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2216
    (mov_r64_r64_effect_step 0x100002216 0x4c 0xe7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2219 from e.rip, decodePc _ (by decide)]
      change (gpr s 0) = 5 ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v0,v12,v14⟩ := inv
      change (gpr t 0) = 5 ∧ (gpr t 7) = q.fd ∧ PinnedPath (gpr t 14)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 12 := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w7,w14]
      exact ⟨v0,v12,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2219 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2219] [0x2219] from rfl))

private noncomputable def ins221b : Certificate σ :=
  certifyAt (σ := σ) installFound 0x221b
    (test_r64_r64_effect_step 0x10000221b 0x48 0xd2 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x221e from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 14) at inv
      have v14 := inv
      change PinnedPath (gpr t 14)
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x221e from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2230] [0x2230] from rfl))

private noncomputable def ins221e (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installFound 0x221e
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000221e) (jcc_rel8_effect_step 0x10000221e 8 0x1f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x223f else pcAt 0x2220)) t
      split
      · exact True.intro
      · change PinnedPath (gpr s 14) at inv
        have v14 := inv
        change PinnedPath (gpr t 14)
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x223f else pcAt 0x2220)) t) (frontier 0x221e s)
      cases branch : cond s 8
      · exact (show Included [0x2230] [0x2230] from rfl)
      · exact (show Included [] [0x2230] from rfl))

private noncomputable def ins2220 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2220
    (test_r64_r64_effect_step 0x100002220 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2223 from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 14) at inv
      have v14 := inv
      change PinnedPath (gpr t 14)
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      rw [w14]
      exact v14) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2223 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2230] [0x2230] from rfl))

private noncomputable def ins2223 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2223
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002223) (jcc_rel8_effect_step 0x100002223 8 0x1a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [e.rip]
      change Facts q (indexOfPc (if cond s 8 then pcAt 0x223f else pcAt 0x2225)) t
      split
      · exact True.intro
      · change PinnedPath (gpr s 14) at inv
        have v14 := inv
        change PinnedPath (gpr t 14)
        have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.rip]; decide) rfl
        rw [w14]
        exact v14) (by
      intro s t e
      unfold Progress
      rw [e.rip]
      rw [ite_eq_right (by decide)]
      change Included
        (frontier (indexOfPc (if cond s 8 then pcAt 0x223f else pcAt 0x2225)) t) (frontier 0x2223 s)
      cases branch : cond s 8
      · exact (show Included [0x2230] [0x2230] from rfl)
      · exact (show Included [] [0x2230] from rfl))

private noncomputable def ins2225 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2225
    (mov_r32_imm32_effect_step 0x100002225 0xbf (by decide) 0xa)
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x222a from e.rip, decodePc _ (by decide)]
      change PinnedPath (gpr s 14) at inv
      have v14 := inv
      change (gpr t 7) = 10 ∧ PinnedPath (gpr t 14)
      have w7 : gpr t 7 = 0xa := e.writes
      have w14 : gpr t 14 = gpr s 14 := e.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w7,w14]
      exact ⟨rfl,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x222a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2230] [0x2230] from rfl))

private noncomputable def ins222a : Certificate σ :=
  certifyAt (σ := σ) installFound 0x222a
    (mov_r64_r64_effect_step 0x10000222a 0x4c 0xf6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x222d from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 10 ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v7,v14⟩ := inv
      change (gpr t 7) = 10 ∧ PinnedPath (gpr t 6)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 14 := e.writes
      rw [w7,w6]
      exact ⟨v7,v14⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x222d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2230] [0x2230] from rfl))

private noncomputable def ins222d : Certificate σ :=
  certifyAt (σ := σ) installFound 0x222d
    (mov_r64_r64_effect_step 0x10000222d 0x48 0xda (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2230 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 10 ∧ PinnedPath (gpr s 6) at inv
      obtain ⟨v7,v6⟩ := inv
      change (gpr t 7) = 10 ∧ PinnedPath (gpr t 6)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      rw [w7,w6]
      exact ⟨v7,v6⟩) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2230 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x2230] [0x2230] from rfl))

private noncomputable def ins2230 (wide : 0x100100000 ≤ memoryLimit σ) : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2230
    (call_rel32_effect_step_data 0x100002230 0x1b (Nat.lt_of_lt_of_le (by decide) wide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2250 from e.rip, decodePc _ (by decide)]
      change (gpr s 7) = 10 ∧ PinnedPath (gpr s 6) at inv
      obtain ⟨v7,v6⟩ := inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp [callEffect]) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp [callEffect]) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp [callEffect]) rfl
      rw [w7,w6,w2]
      exact .install v7 v6) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2250 from e.rip,decodePc _ (by decide)]
      exact (show [0x2230] = [0x2230] ∧ Included [0x225d] [0x225d] from ⟨rfl,rfl⟩))

private noncomputable def ins2235 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2235
    (xor_r32_r32_rex_effect_step 0x100002235 0x45 0xff (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2238 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2238 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2238 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2238
    (test_r64_r64_effect_step 0x100002238 0x48 0xc0 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x223b from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x223b from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins223b : Certificate σ :=
  certifyAt (σ := σ) installFound 0x223b
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000223b 9 0x41 (by decide) 0xc7 (by decide) c))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x223f from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x223f from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins223f : Certificate σ :=
  certifyAt (σ := σ) installFound 0x223f
    (mov_r32_r32_rex_effect_step 0x10000223f 0x44 0xf8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2242 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2242 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2242 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2242
    (pop_r64_effect_step_data 0x100002242 0x5b (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2243 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2243 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2243 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2243
    (pop_r64_rex_effect_step_data 0x100002243 0x41 0x5c (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2245 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2245 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2245 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2245
    (pop_r64_rex_effect_step_data 0x100002245 0x41 0x5e (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2247 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2247 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2247 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2247
    (pop_r64_rex_effect_step_data 0x100002247 0x41 0x5f (by decide) (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2249 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2249 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2249 : Certificate σ :=
  certifyAt (σ := σ) installFound 0x2249
    (pop_r64_effect_step_data 0x100002249 0x5d (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x224a from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x224a from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def ins2250 : Certificate σ :=
  certifyAt (σ := σ) wrapperFound 0x2250
    (push_r64_effect_step_data 0x100002250 0x55 (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2251 from e.rip, decodePc _ (by decide)]
      change PairArgs q (gpr s 7) (gpr s 6) (gpr s 2) at inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by simp) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by simp) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by simp) rfl
      rw [w7,w6,w2]
      exact inv) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2251 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x225d] [0x225d] from rfl))

private noncomputable def ins2251 : Certificate σ :=
  certifyAt (σ := σ) wrapperFound 0x2251
    (mov_r64_r64_effect_step 0x100002251 0x48 0xe5 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2254 from e.rip, decodePc _ (by decide)]
      change PairArgs q (gpr s 7) (gpr s 6) (gpr s 2) at inv
      change PairArgs q (gpr t 7) (gpr t 6) (gpr t 2)
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
      rw [w7,w6,w2]
      exact inv) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2254 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x225d] [0x225d] from rfl))

private noncomputable def ins2254 : Certificate σ :=
  certifyAt (σ := σ) wrapperFound 0x2254
    (mov_r64_r64_effect_step 0x100002254 0x48 0xf8 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2257 from e.rip, decodePc _ (by decide)]
      change PairArgs q (gpr s 7) (gpr s 6) (gpr s 2) at inv
      change PairArgs q (gpr t 0) (gpr t 6) (gpr t 2)
      have w0 : gpr t 0 = gpr s 7 := e.writes
      have w6 : gpr t 6 = gpr s 6 := e.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      rw [w0,w6,w2]
      exact inv) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2257 from e.rip,decodePc _ (by decide)]
      exact (show Included [0x225d] [0x225d] from rfl))

private noncomputable def ins2257 : Certificate σ :=
  certifyAt (σ := σ) wrapperFound 0x2257
    (mov_r64_r64_effect_step 0x100002257 0x48 0xf7 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x225a from e.rip, decodePc _ (by decide)]
      change PairArgs q (gpr s 0) (gpr s 6) (gpr s 2) at inv
      change PairArgs q (gpr t 0) (gpr t 7) (gpr t 2)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 6 := e.writes
      have w2 : gpr t 2 = gpr s 2 := e.agrees.agree (.reg 2) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      rw [w0,w7,w2]
      exact inv) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x225a from e.rip,decodePc _ (by decide)]
      exact (show Included [0x225d] [0x225d] from rfl))

private noncomputable def ins225a : Certificate σ :=
  certifyAt (σ := σ) wrapperFound 0x225a
    (mov_r64_r64_effect_step 0x10000225a 0x48 0xd6 (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x225d from e.rip, decodePc _ (by decide)]
      change PairArgs q (gpr s 0) (gpr s 7) (gpr s 2) at inv
      change PairArgs q (gpr t 0) (gpr t 7) (gpr t 6)
      have w0 : gpr t 0 = gpr s 0 := e.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w7 : gpr t 7 = gpr s 7 := e.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have w6 : gpr t 6 = gpr s 2 := e.writes
      rw [w0,w7,w6]
      exact inv) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x225d from e.rip,decodePc _ (by decide)]
      exact (show Included [0x225d] [0x225d] from rfl))

private noncomputable def ins225f : Certificate σ :=
  certifyAt (σ := σ) wrapperFound 0x225f
    (pop_r64_effect_step_data 0x10000225f 0x5d (by decide) (by decide))
    rfl rfl (by decide) (by
      intro q s t slot inv e
      rw [show t.RIP = pcAt 0x2260 from e.rip, decodePc _ (by decide)]
      exact True.intro) (by
      intro s t e
      unfold Progress
      rw [show t.RIP = pcAt 0x2260 from e.rip,decodePc _ (by decide)]
      exact (show Included [] [] from rfl))

private noncomputable def segment0 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1030, ins1033 wide, ins1039, ins103a, ins103d, ins103f, ins1041, ins1042, ins1043, ins1046, ins1049, ins104c, ins104f, ins1053, ins1060, ins1064, ins1067, ins106a, ins106f, ins1074, ins1078 wide, ins107a, ins107d, ins1084, ins1090, ins1095, ins109a, ins109d, ins10a6, ins10aa wide]

private noncomputable def segment30 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins10ac, ins10af wide, ins10b1, ins10b5, ins10b9, ins10be, ins10c0, ins10c3 wide, ins10c5 wide, ins10c7, ins10d0, ins10d5, ins10d8 wide, ins10da wide, ins10dc, ins10df, ins10e1, ins10e4 wide, ins10e6 wide, ins10e8, ins10eb, ins10ee wide, ins10f0 wide, ins10f2, ins10f9, ins10fc wide, ins10fe, ins1100, ins1103 wide, ins1109 wide]

private noncomputable def segment60 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins110b, ins110e, ins1112, ins1115, ins1119, ins111a, ins111c, ins111e, ins111f, ins1750, ins1751, ins1754, ins1756, ins1758, ins175a, ins175c, ins175d, ins1761, ins1767, ins1769, ins1770, ins1773, ins1777, ins177e, ins1782, ins1785 wide, ins178a, ins178d, ins178f, ins1796 wide]

private noncomputable def segment90 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1798, ins179a, ins179c wide, ins17a2 wide, ins17a7, ins17b0, ins17b5, ins17b8, ins17bf wide, ins17c4, ins17c6 wide, ins17c8, ins17ca wide, ins17cf, ins17d3, ins17d7, ins17de, ins17e1, ins17e5, ins17e8 wide, ins17ed, ins17f1 wide, ins17f3, ins17f6, ins17fc wide, ins17fe, ins1800, ins1807, ins180c, ins180f]

private noncomputable def segment120 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1812 wide, ins1814, ins1819 wide, ins181b, ins1820, ins1825, ins182a wide, ins182f, ins1832 wide, ins1834, ins1838 wide, ins183a, ins183c, ins1840 wide, ins1842, ins1849, ins184e, ins1853, ins1858, ins185c wide, ins1861, ins1863, ins1867, ins186b, ins186d, ins186f, ins1871 wide, ins1873, ins1876, ins1879]

private noncomputable def segment150 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins187d wide, ins1883, ins1887, ins1888, ins188a, ins188c, ins188e, ins1890, ins18a0, ins18a1, ins18a4, ins18a6, ins18a8, ins18aa, ins18ac, ins18ad, ins18b4, ins18b6, ins18b8, ins18bf, ins18c6, ins18cd, ins18d4 wide, ins18d9, ins18db wide, ins18e1, ins18e4 wide, ins18ea, ins18ec wide, ins18f2]

private noncomputable def segment180 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins18f5 wide, ins18fb, ins18fe wide, ins1904, ins190b wide, ins1910, ins1913, ins191a, ins191f, ins1924, ins192b, ins192e, ins1931 wide, ins1937, ins193e, ins1941, ins1944 wide, ins1949, ins194c, ins1951, ins1956, ins1959 wide, ins195f, ins1966, ins196d, ins1970 wide, ins1975, ins1978, ins197b wide, ins1980]

private noncomputable def segment210 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1987, ins198a wide, ins198f, ins1996 wide, ins199b, ins19a2, ins19a9 wide, ins19ae wide, ins19b3, ins19b6 wide, ins19bc, ins19bf wide, ins19c5, ins19c8 wide, ins19ce, ins19d5, ins19dc, ins19e1 wide, ins19e6, ins19e9 wide, ins19ef, ins19f6, ins19fd, ins1a00 wide, ins1a05, ins1a0c, ins1a0f wide, ins1a14, ins1a1b, ins1a1e wide]

private noncomputable def segment240 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1a23, ins1a2a wide, ins1a2f, ins1a36, ins1a39, ins1a3e, ins1a40, ins1a44, ins1a47, ins1a4a wide, ins1a50, ins1a55, ins1a59, ins1a60, ins1a67 wide, ins1a69, ins1a70, ins1a72, ins1a74 wide, ins1a7a, ins1a7f, ins1a84, ins1a87, ins1a8c, ins1a8f, ins1a92 wide, ins1a94 wide, ins1a96, ins1a98 wide, ins1a9a]

private noncomputable def segment270 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1aa0, ins1aa3, ins1aa8 wide, ins1aad, ins1ab3, ins1ab6, ins1ab9 wide, ins1abb, ins1abf, ins1ac3, ins1ac6 wide, ins1acb, ins1ad1 wide, ins1ad3, ins1ad6, ins1adb wide, ins1ae0 wide, ins1ae2, ins1af0, ins1af7, ins1afa wide, ins1aff, ins1b01, ins1b05, ins1b07, ins1b09 wide, ins1b0f, ins1b14, ins1b19, ins1b1d]

private noncomputable def segment300 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1b20 wide, ins1b26, ins1b2e wide, ins1b34, ins1b3b, ins1b42 wide, ins1b47 wide, ins1b4c, ins1b53, ins1b57, ins1b5c wide, ins1b61, ins1b64 wide, ins1b6a, ins1b6f, ins1b72, ins1b77, ins1b7e, ins1b85, ins1b89, ins1b90, ins1b93 wide, ins1b98, ins1b9f, ins1ba2 wide, ins1ba7, ins1baa, ins1bad, ins1bb0, ins1bb3]

private noncomputable def segment330 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1bb8 wide, ins1bbd, ins1bc0, ins1bc3, ins1bc6, ins1bc9, ins1bce wide, ins1bd3, ins1bd6, ins1bd9, ins1bdc, ins1be1 wide, ins1be6, ins1bed, ins1bf0 wide, ins1bf5, ins1bf8, ins1bfb wide, ins1c00, ins1c07, ins1c0a wide, ins1c0f, ins1c13, ins1c16 wide, ins1c1b, ins1c22, ins1c25 wide, ins1c2a, ins1c30 wide, ins1c35]

private noncomputable def segment360 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1c38, ins1c3c, ins1c41, ins1c43 wide, ins1c48, ins1c4b wide, ins1c51, ins1c58, ins1c5b wide, ins1c61, ins1c64, ins1c68, ins1c6f, ins1c72 wide, ins1c78, ins1c7a, ins1c81, ins1c85 wide, ins1c87, ins1c90, ins1c93, ins1c96, ins1c9d, ins1ca2, ins1ca7, ins1caa, ins1cb3, ins1cb5, ins1cb7 wide, ins1cb9]

private noncomputable def segment390 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1cbd, ins1cc2, ins1cc5, ins1cc9, ins1ccd wide, ins1ccf, ins1cd2 wide, ins1cd4, ins1cda, ins1cdd, ins1ce0, ins1ce4, ins1ceb, ins1cef, ins1cf2, ins1cf5 wide, ins1cfa, ins1cfd wide, ins1cff, ins1d01, ins1d03 wide, ins1d05, ins1d09, ins1d10, ins1d17, ins1d1b, ins1d20, ins1d25, ins1d28, ins1d2a]

private noncomputable def segment420 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1d2f, ins1d33 wide, ins1d35, ins1d38 wide, ins1d3e, ins1d45, ins1d4c, ins1d4f wide, ins1d54, ins1d57, ins1d5a wide, ins1d5f, ins1d63 wide, ins1d69, ins1d70, ins1d77 wide, ins1d7c, ins1d7f, ins1d82 wide, ins1d87, ins1d8e, ins1d91, ins1d96, ins1d98, ins1d9c, ins1d9f, ins1da2 wide, ins1da8, ins1dab, ins1db2 wide]

private noncomputable def segment450 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1db4, ins1dc0, ins1dc5, ins1dca, ins1dd1, ins1dd4 wide, ins1dd9, ins1de0, ins1de3 wide, ins1de8, ins1deb, ins1df1, ins1df4 wide, ins1dfa, ins1dff, ins1e02, ins1e05, ins1e09, ins1e0c, ins1e0f wide, ins1e11, ins1e17 wide, ins1e19, ins1e1c, ins1e1f, ins1e22, ins1e29 wide, ins1e2b, ins1e30, ins1e33]

private noncomputable def segment480 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1e3a, ins1e3d, ins1e40, ins1e43, ins1e46 wide, ins1e4b, ins1e4e, ins1e55 wide, ins1e5a, ins1e5d wide, ins1e5f, ins1e66, ins1e69, ins1e6c wide, ins1e71, ins1e74, ins1e77, ins1e7a wide, ins1e7f, ins1e86 wide, ins1e8b, ins1e8f, ins1e93 wide, ins1e95, ins1e9c, ins1ea0 wide, ins1ea6, ins1ea9 wide, ins1eaf, ins1eb6]

private noncomputable def segment510 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1ebd wide, ins1ec2, ins1ec9, ins1ecc wide, ins1ed1 wide, ins1ed6, ins1eda wide, ins1ee0, ins1ee5, ins1eea, ins1ef0, ins1ef3 wide, ins1ef9, ins1f00, ins1f07 wide, ins1f0c wide, ins1f11, ins1f18 wide, ins1f1d, ins1f24, ins1f27 wide, ins1f2c wide, ins1f31, ins1f38, ins1f3b wide, ins1f40, ins1f47 wide, ins1f4c, ins1f4e, ins1f50 wide]

private noncomputable def segment540 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1f52, ins1f59, ins1f60, ins1f63, ins1f67 wide, ins1f6d, ins1f70, ins1f73, ins1f76, ins1f79, ins1f7c, ins1f7e wide, ins1f80, ins1f86, ins1f8d, ins1f92 wide, ins1f97, ins1f9a wide, ins1fa0, ins1fa7, ins1fae, ins1fb1 wide, ins1fb6, ins1fbd, ins1fc0 wide, ins1fc5, ins1fcc, ins1fcf wide, ins1fd4, ins1fdb wide]

private noncomputable def segment570 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins1fe0, ins1fe7 wide, ins1fe9, ins1fed, ins1ff4, ins1ffb, ins1ffe wide, ins2000, ins2007 wide, ins2009, ins2010, ins2017 wide, ins201c, ins2023, ins202a wide, ins202f, ins2033, ins2035, ins203c, ins203f wide, ins2044, ins204b, ins204e wide, ins2053, ins205a, ins205d, ins2060 wide, ins2065, ins2068, ins206d]

private noncomputable def segment600 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins2071 wide, ins2073, ins207a, ins207d wide, ins2082, ins2085, ins2088, ins208f, ins2090, ins2092, ins2094, ins2096, ins2098, ins209a, ins209e, ins20a5, ins20a9, ins20ae, ins20b3 wide, ins20b8, ins20bb wide, ins20bd, ins20c1, ins20c6, ins20cb wide, ins20d0, ins20d3 wide, ins20d5, ins20da, ins20e3]

private noncomputable def segment630 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins20e6, ins20e9 wide, ins20eb, ins20f2, ins20f9, ins2100, ins2107, ins210e, ins2115, ins211c, ins2127, ins212e, ins2135, ins213c, ins2143, ins2146, ins214a, ins2151, ins215c, ins2167, ins2171, ins2178, ins217f, ins2182 wide, ins2187, ins218a, ins218d wide, ins2192, ins2195, ins219a wide]

private noncomputable def segment660 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins219f, ins21a6, ins21ad, ins21b2 wide, ins21b7, ins21bc, ins21d0, ins21d1, ins21d4, ins21d6, ins21d8, ins21da, ins21db, ins21de, ins21e1, ins21e3, ins21e8, ins21ed, ins21f2, ins21f5, ins21f8 wide, ins21fa, ins21fd, ins2200, ins2203, ins2206, ins2209 wide, ins220e, ins2211, ins2216]

private noncomputable def segment690 (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  [ins221b, ins221e wide, ins2220, ins2223 wide, ins2225, ins222a, ins222d, ins2230 wide, ins2235, ins2238, ins223b, ins223f, ins2242, ins2243, ins2245, ins2247, ins2249, ins2250, ins2251, ins2254, ins2257, ins225a, ins225f]

noncomputable def instructions (wide : 0x100100000 ≤ memoryLimit σ) : List (Certificate σ) :=
  segment0 wide ++ segment30 wide ++ segment60 wide ++ segment90 wide ++ segment120 wide ++ segment150 wide ++ segment180 wide ++ segment210 wide ++ segment240 wide ++ segment270 wide ++ segment300 wide ++ segment330 wide ++ segment360 wide ++ segment390 wide ++ segment420 wide ++ segment450 wide ++ segment480 wide ++ segment510 wide ++ segment540 wide ++ segment570 wide ++ segment600 wide ++ segment630 wide ++ segment660 wide ++ segment690 wide

inductive Continuation : Nat → Nat → Prop where
  | from1785 : Continuation 0x1785 0x178a
  | from17bf : Continuation 0x17bf 0x17c4
  | from17e8 : Continuation 0x17e8 0x17ed
  | from182a : Continuation 0x182a 0x182f
  | from185c : Continuation 0x185c 0x1861
  | from18d4 : Continuation 0x18d4 0x18d9
  | from190b : Continuation 0x190b 0x1910
  | from1944 : Continuation 0x1944 0x1949
  | from1970 : Continuation 0x1970 0x1975
  | from197b : Continuation 0x197b 0x1980
  | from198a : Continuation 0x198a 0x198f
  | from19a9 : Continuation 0x19a9 0x19ae
  | from19e1 : Continuation 0x19e1 0x19e6
  | from1a00 : Continuation 0x1a00 0x1a05
  | from1a0f : Continuation 0x1a0f 0x1a14
  | from1a1e : Continuation 0x1a1e 0x1a23
  | from1aa8 : Continuation 0x1aa8 0x1aad
  | from1ac6 : Continuation 0x1ac6 0x1acb
  | from1adb : Continuation 0x1adb 0x1ae0
  | from1afa : Continuation 0x1afa 0x1aff
  | from1b42 : Continuation 0x1b42 0x1b47
  | from1b5c : Continuation 0x1b5c 0x1b61
  | from1b93 : Continuation 0x1b93 0x1b98
  | from1ba2 : Continuation 0x1ba2 0x1ba7
  | from1bb8 : Continuation 0x1bb8 0x1bbd
  | from1bce : Continuation 0x1bce 0x1bd3
  | from1be1 : Continuation 0x1be1 0x1be6
  | from1bf0 : Continuation 0x1bf0 0x1bf5
  | from1bfb : Continuation 0x1bfb 0x1c00
  | from1c0a : Continuation 0x1c0a 0x1c0f
  | from1c16 : Continuation 0x1c16 0x1c1b
  | from1c25 : Continuation 0x1c25 0x1c2a
  | from1c43 : Continuation 0x1c43 0x1c48
  | from1cf5 : Continuation 0x1cf5 0x1cfa
  | from1d4f : Continuation 0x1d4f 0x1d54
  | from1d5a : Continuation 0x1d5a 0x1d5f
  | from1d77 : Continuation 0x1d77 0x1d7c
  | from1dd4 : Continuation 0x1dd4 0x1dd9
  | from1de3 : Continuation 0x1de3 0x1de8
  | from1e46 : Continuation 0x1e46 0x1e4b
  | from1e55 : Continuation 0x1e55 0x1e5a
  | from1e6c : Continuation 0x1e6c 0x1e71
  | from1e86 : Continuation 0x1e86 0x1e8b
  | from1ecc : Continuation 0x1ecc 0x1ed1
  | from1f07 : Continuation 0x1f07 0x1f0c
  | from1f27 : Continuation 0x1f27 0x1f2c
  | from1f92 : Continuation 0x1f92 0x1f97
  | from1fb1 : Continuation 0x1fb1 0x1fb6
  | from1fc0 : Continuation 0x1fc0 0x1fc5
  | from1fcf : Continuation 0x1fcf 0x1fd4
  | from202a : Continuation 0x202a 0x202f
  | from203f : Continuation 0x203f 0x2044
  | from204e : Continuation 0x204e 0x2053
  | from2060 : Continuation 0x2060 0x2065
  | from207d : Continuation 0x207d 0x2082
  | from20b3 : Continuation 0x20b3 0x20b8
  | from20cb : Continuation 0x20cb 0x20d0
  | from2182 : Continuation 0x2182 0x2187
  | from218d : Continuation 0x218d 0x2192
  | from219a : Continuation 0x219a 0x219f
  | from21b2 : Continuation 0x21b2 0x21b7
  | from2209 : Continuation 0x2209 0x220e
  | from2230 : Continuation 0x2230 0x2235
  | from1072 : Continuation 0x1072 0x1074
  | from10a4 : Continuation 0x10a4 0x10a6
  | from1929 : Continuation 0x1929 0x192b
  | from1954 : Continuation 0x1954 0x1956
  | from1a42 : Continuation 0x1a42 0x1a44
  | from1a8a : Continuation 0x1a8a 0x1a8c
  | from1b17 : Continuation 0x1b17 0x1b19
  | from1c56 : Continuation 0x1c56 0x1c58
  | from1c6d : Continuation 0x1c6d 0x1c6f
  | from1cb1 : Continuation 0x1cb1 0x1cb3
  | from1cc7 : Continuation 0x1cc7 0x1cc9
  | from1d0e : Continuation 0x1d0e 0x1d10
  | from1d2d : Continuation 0x1d2d 0x1d2f
  | from1d9a : Continuation 0x1d9a 0x1d9c
  | from1dc8 : Continuation 0x1dc8 0x1dca
  | from1e07 : Continuation 0x1e07 0x1e09
  | from1ee8 : Continuation 0x1ee8 0x1eea
  | from1ff2 : Continuation 0x1ff2 0x1ff4
  | from20a3 : Continuation 0x20a3 0x20a5
  | from20f0 : Continuation 0x20f0 0x20f2
  | from2141 : Continuation 0x2141 0x2143
  | from21f0 : Continuation 0x21f0 0x21f2
  | from2219 : Continuation 0x2219 0x221b
  | from225d : Continuation 0x225d 0x225f

def advance (q : Resources) (i : Nat) (result : Word) : Resources :=
  if i ∈ [0x1929,0x1a42,0x1d9a,0x21f0] then {q with fd := result}
  else if i = 0x1c56 then {q with pid := result}
  else q

def Saved (i : Nat) (s t : X86.State σ) : Prop :=
  Kept s t ∧ (i = 0x21f0 → gpr t 7 = gpr s 7)

omit [DataModel σ] [StackModel σ] [Bindings] translation events [MemoryModel σ] in
private theorem continued {i j : Nat} (q : Resources) (c : Continuation i j)
    (keep : Saved i s t) (inv : Facts q i s) :
    Facts (advance q i (gpr t 0)) j t := by
  cases c with
  | from1785 => trivial
  | from17bf => trivial
  | from17e8 => 
      change (gpr s 12) = 0x10002c0d0 at inv
      have v12 := inv
      change (gpr t 12) = 0x10002c0d0
      rw [keep.1 12 (by decide)]
      exact v12
  | from182a => trivial
  | from185c => trivial
  | from18d4 => trivial
  | from190b => trivial
  | from1944 => 
      change (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100030210 ∧ (gpr s 3) = q.fd at inv
      obtain ⟨v7,v6,v3⟩ := inv
      change (gpr t 3) = q.fd
      rw [keep.1 3 (by decide)]
      exact v3
  | from1970 => trivial
  | from197b => trivial
  | from198a => trivial
  | from19a9 => trivial
  | from19e1 => trivial
  | from1a00 => trivial
  | from1a0f => trivial
  | from1a1e => trivial
  | from1aa8 => 
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 15 (by decide)]
      exact ⟨v14,v15⟩
  | from1ac6 => 
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 15 (by decide)]
      exact ⟨v14,v15⟩
  | from1adb => 
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 15 (by decide)]
      exact ⟨v14,v15⟩
  | from1afa => 
      change (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 15 (by decide)]
      exact ⟨v14,v15⟩
  | from1b42 => trivial
  | from1b5c => trivial
  | from1b93 => trivial
  | from1ba2 => trivial
  | from1bb8 => trivial
  | from1bce => trivial
  | from1be1 => trivial
  | from1bf0 => trivial
  | from1bfb => trivial
  | from1c0a => trivial
  | from1c16 => trivial
  | from1c25 => trivial
  | from1c43 => trivial
  | from1cf5 => 
      change (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      rw [keep.1 15 (by decide),keep.1 14 (by decide)]
      exact ⟨v15,v14⟩
  | from1d4f => trivial
  | from1d5a => trivial
  | from1d77 => trivial
  | from1dd4 => 
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 12 (by decide)]
      exact ⟨v14,v12⟩
  | from1de3 => 
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 12 (by decide)]
      exact ⟨v14,v12⟩
  | from1e46 => 
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 12 (by decide)]
      exact ⟨v14,v12⟩
  | from1e55 => 
      change (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 12 (by decide)]
      exact ⟨v14,v12⟩
  | from1e6c => 
      change (gpr s 14) = q.fd ∧ (gpr s 3) = 0x100040350 at inv
      obtain ⟨v14,v3⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 3) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 3 (by decide)]
      exact ⟨v14,v3⟩
  | from1e86 => trivial
  | from1ecc => trivial
  | from1f07 => trivial
  | from1f27 => trivial
  | from1f92 => trivial
  | from1fb1 => trivial
  | from1fc0 => trivial
  | from1fcf => trivial
  | from202a => trivial
  | from203f => trivial
  | from204e => trivial
  | from2060 => trivial
  | from207d => trivial
  | from20b3 => trivial
  | from20cb => trivial
  | from2182 => trivial
  | from218d => trivial
  | from219a => trivial
  | from21b2 => trivial
  | from2209 => 
      change (gpr s 7) = q.fd ∧ (gpr s 12) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v7,v12,v14⟩ := inv
      change (gpr t 12) = q.fd ∧ PinnedPath (gpr t 14)
      rw [keep.1 12 (by decide),keep.1 14 (by decide)]
      exact ⟨v12,v14⟩
  | from2230 => trivial
  | from1072 => 
      change (gpr s 0) = 1 ∧ Sink q (gpr s 7) ∧ Sink q (gpr s 3) at inv
      obtain ⟨v0,v7,v3⟩ := inv
      change Sink q (gpr t 3)
      rw [keep.1 3 (by decide)]
      exact v3
  | from10a4 => 
      change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 2) = (-1) ∧ Sink q (gpr s 3) at inv
      obtain ⟨v0,v6,v2,v3⟩ := inv
      change Sink q (gpr t 3)
      rw [keep.1 3 (by decide)]
      exact v3
  | from1929 => 
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241 ∧ (gpr s 2) = 420 at inv
      obtain ⟨v0,v7,v6,v2⟩ := inv
      change (gpr t 0) = gpr t 0
      exact rfl
  | from1954 => trivial
  | from1a42 => 
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 ∧ (gpr s 2) = 0 at inv
      obtain ⟨v0,v7,v6,v2⟩ := inv
      change (gpr t 0) = gpr t 0
      exact rfl
  | from1a8a => 
      change (gpr s 0) = 11 ∧ (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
      obtain ⟨v0,v7,v6,v2,v14,v15⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 15) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 15 (by decide)]
      exact ⟨v14,v15⟩
  | from1b17 => trivial
  | from1c56 => 
      change (gpr s 0) = 22 at inv
      have v0 := inv
      change (gpr t 0) = gpr t 0
      exact rfl
  | from1c6d => 
      change (gpr s 0) = 5 ∧ (gpr s 7) = q.wr.signExtend 64 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v7,v14⟩ := inv
      change (gpr t 14) = q.pid
      rw [keep.1 14 (by decide)]
      exact v14
  | from1cb1 => 
      change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 2) = (-1) ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v6,v2,v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      rw [keep.1 15 (by decide),keep.1 14 (by decide)]
      exact ⟨v15,v14⟩
  | from1cc7 => 
      change (gpr s 0) = 0 ∧ (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v7,v6,v2,v15,v14⟩ := inv
      change (gpr t 15) = 0x100040350 ∧ (gpr t 14) = q.pid
      rw [keep.1 15 (by decide),keep.1 14 (by decide)]
      exact ⟨v15,v14⟩
  | from1d0e => 
      change (gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v7,v14⟩ := inv
      change (gpr t 14) = q.pid
      rw [keep.1 14 (by decide)]
      exact v14
  | from1d2d => 
      change (gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 2) = 0 ∧ (gpr s 10) = 0 ∧ (gpr s 14) = q.pid at inv
      obtain ⟨v0,v7,v2,v10,v14⟩ := inv
      change (gpr t 14) = q.pid
      rw [keep.1 14 (by decide)]
      exact v14
  | from1d9a => 
      change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 ∧ (gpr s 2) = 0 at inv
      obtain ⟨v0,v7,v6,v2⟩ := inv
      change (gpr t 0) = gpr t 0
      exact rfl
  | from1dc8 => 
      change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v0,v7,v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 12 (by decide)]
      exact ⟨v14,v12⟩
  | from1e07 => 
      change (gpr s 0) = 0 ∧ (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
      obtain ⟨v0,v7,v6,v2,v14,v12⟩ := inv
      change (gpr t 14) = q.fd ∧ (gpr t 12) = 0x100040350
      rw [keep.1 14 (by decide),keep.1 12 (by decide)]
      exact ⟨v14,v12⟩
  | from1ee8 => trivial
  | from1ff2 => trivial
  | from20a3 => trivial
  | from20f0 => trivial
  | from2141 => trivial
  | from21f0 => 
      change (gpr s 0) = 4 ∧ PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241 at inv
      obtain ⟨v0,v7,v6⟩ := inv
      change (gpr t 0) = gpr t 0 ∧ PinnedPath (gpr t 7)
      rw [keep.2 rfl]
      exact ⟨rfl,v7⟩
  | from2219 => 
      change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd ∧ PinnedPath (gpr s 14) at inv
      obtain ⟨v0,v7,v14⟩ := inv
      change PinnedPath (gpr t 14)
      rw [keep.1 14 (by decide)]
      exact v14
  | from225d => trivial

inductive Reach (wide : 0x100100000 ≤ memoryLimit σ) : Resources → X86.State σ → Prop where
  | beginAt {s : X86.State σ} (q : Resources) (fresh : q.Fresh)
      (ip : s.RIP = pcAt 0x1750 ∨ s.RIP = pcAt 0x18a0) : Reach wide q s
  | cpu {s t : X86.State σ} {q : Resources} (before : Reach wide q s)
      (ins : Startup.Site σ) (member : ins ∈ (instructions (σ := σ) wide).map Certificate.instr)
      (ip : s.RIP = pcAt ins.start) (mapped : Mapped image s)
      (ready : ReadyToStep s) (access : ins.pre s) (stack : Slots q ins.start s)
      (step : stepTo s t) : Reach wide q t
  | resume {s t : X86.State σ} {q : Resources} {i j : Nat}
      (before : Reach wide q s) (edge : Continuation i j)
      (ip : s.RIP = pcAt i) (ret : t.RIP = pcAt j) (abi : Saved i s t)
      (fresh : (advance q i (gpr t 0)).Fresh) : Reach wide (advance q i (gpr t 0)) t

theorem Reach.facts {wide : 0x100100000 ≤ memoryLimit σ} {q : Resources}
    (h : Reach wide q s) : q.Fresh ∧ Facts q (indexOfPc s.RIP) s := by
  induction h with
  | beginAt q fresh ip =>
    refine ⟨fresh,?_⟩
    rcases ip with ip|ip <;> rw [ip] <;> trivial
  | @cpu s t q _ ins member ip mapped ready access slots go ih =>
    obtain ⟨cert,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨u,st,_,post⟩ := cert.placed s mapped ready access
    cases CoreTransfer.deterministic go st
    rw [ip,decodePc _ cert.bound] at ih
    exact ⟨ih.1,cert.maintain _ _ _ slots ih.2 post⟩
  | @resume s t q i j _ edge ip ret abi fresh ih =>
    have bounds : i < 0x2324 ∧ j < 0x2324 := by cases edge <;> decide
    rw [ip,decodePc _ bounds.1] at ih
    rw [ret,decodePc _ bounds.2]
    exact ⟨fresh,continued q edge abi ih.2⟩

inductive Permitted (q : Resources) (nr x y z w : Word) : Prop where
  | pair : PairArgs q nr x y → Permitted q nr x y z w
  | read : nr = 0 → (x = q.fd ∨ x = q.rd.signExtend 64) →
      y = 0x100040350 → z = 8192 → Permitted q nr x y z w
  | write : nr = 1 → Sink q x → Permitted q nr x y z w
  | browse : nr = 4 → x = 0x10002c0d0 → y = 0 → z = 0 → Permitted q nr x y z w
  | content : nr = 4 → x = 0x10002c0d0 → y = 0x241 → z = 420 → Permitted q nr x y z w
  | install : nr = 4 → PinnedPath x → y = 0x241 → Permitted q nr x y z w
  | close : nr = 5 → (x = q.fd ∨ x = q.rd.signExtend 64 ∨ x = q.wr.signExtend 64) →
      Permitted q nr x y z w
  | listDir : nr = 11 → x = q.fd → y = 0x100040350 → z = 8192 → Permitted q nr x y z w
  | fork : nr = 22 → Permitted q nr x y z w
  | exec : nr = 23 → x = 0x10000317f → Permitted q nr x y z w
  | wait : nr = 24 → x = q.pid → z = 0 → w = 0 → Permitted q nr x y z w
  | exit : nr = 25 → (x = 126 ∨ x = 127) → Permitted q nr x y z w
  | poll : nr = 30 → y = 1 → z = -1 → Permitted q nr x y z w

def calls : List Word := [0,1,4,5,8,10,11,12,15,22,23,24,25,27,28,30]

omit [Bindings] in
theorem Permitted.numbers {q : Resources} {n a b c d : Word} (p : Permitted q n a b c d) :
    n ∈ calls ∧ n ≠ 34 ∧ n ≠ 35 := by
  cases p with
  | pair p => cases p <;> subst n <;> decide
  | _ => subst n <;> decide

def trapSites : List Nat := [0x1072,0x10a4,0x1929,0x1954,0x1a42,0x1a8a,0x1b17,0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1d9a,0x1dc8,0x1e07,0x1ee8,0x1ff2,0x20a3,0x20df,0x20f0,0x2141,0x21c1,0x21f0,0x2219,0x225d]

theorem issue {wide : 0x100100000 ≤ memoryLimit σ} {q : Resources} (h : Reach wide q s)
    (trap : indexOfPc s.RIP ∈ trapSites) :
    Permitted q (gpr s 0) (gpr s 7) (gpr s 6) (gpr s 2) (gpr s 10) := by
  obtain ⟨fresh,inv⟩ := h.facts
  simp only [trapSites,List.mem_cons,List.not_mem_nil,or_false] at trap
  rcases trap with k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k|k
  · rw [k] at inv
    change (gpr s 0) = 1 ∧ Sink q (gpr s 7) ∧ Sink q (gpr s 3) at inv
    obtain ⟨v0,v7,v3⟩ := inv
    exact .write v0 v7
  · rw [k] at inv
    change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 2) = (-1) ∧ Sink q (gpr s 3) at inv
    obtain ⟨v0,v6,v2,v3⟩ := inv
    exact .poll v0 v6 v2
  · rw [k] at inv
    change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0x241 ∧ (gpr s 2) = 420 at inv
    obtain ⟨v0,v7,v6,v2⟩ := inv
    exact .content v0 v7 v6 v2
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd at inv
    obtain ⟨v0,v7⟩ := inv
    exact .close v0 (.inl v7)
  · rw [k] at inv
    change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 ∧ (gpr s 2) = 0 at inv
    obtain ⟨v0,v7,v6,v2⟩ := inv
    exact .browse v0 v7 v6 v2
  · rw [k] at inv
    change (gpr s 0) = 11 ∧ (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 15) = 0x100040350 at inv
    obtain ⟨v0,v7,v6,v2,v14,v15⟩ := inv
    exact .listDir v0 v7 v6 v2
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd at inv
    obtain ⟨v0,v7⟩ := inv
    exact .close v0 (.inl v7)
  · rw [k] at inv
    change (gpr s 0) = 22 at inv
    have v0 := inv
    exact .fork v0
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.wr.signExtend 64 ∧ (gpr s 14) = q.pid at inv
    obtain ⟨v0,v7,v14⟩ := inv
    exact .close v0 (.inr (.inr v7))
  · rw [k] at inv
    change (gpr s 0) = 30 ∧ (gpr s 6) = 1 ∧ (gpr s 2) = (-1) ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
    obtain ⟨v0,v6,v2,v15,v14⟩ := inv
    exact .poll v0 v6 v2
  · rw [k] at inv
    change (gpr s 0) = 0 ∧ (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 15) = 0x100040350 ∧ (gpr s 14) = q.pid at inv
    obtain ⟨v0,v7,v6,v2,v15,v14⟩ := inv
    exact .read v0 (.inr v7) v6 v2
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64 ∧ (gpr s 14) = q.pid at inv
    obtain ⟨v0,v7,v14⟩ := inv
    exact .close v0 (.inr (.inl v7))
  · rw [k] at inv
    change (gpr s 0) = 24 ∧ (gpr s 7) = q.pid ∧ (gpr s 2) = 0 ∧ (gpr s 10) = 0 ∧ (gpr s 14) = q.pid at inv
    obtain ⟨v0,v7,v2,v10,v14⟩ := inv
    exact .wait v0 v7 v2 v10
  · rw [k] at inv
    change (gpr s 0) = 4 ∧ (gpr s 7) = 0x10002c0d0 ∧ (gpr s 6) = 0 ∧ (gpr s 2) = 0 at inv
    obtain ⟨v0,v7,v6,v2⟩ := inv
    exact .browse v0 v7 v6 v2
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
    obtain ⟨v0,v7,v14,v12⟩ := inv
    exact .close v0 (.inl v7)
  · rw [k] at inv
    change (gpr s 0) = 0 ∧ (gpr s 7) = q.fd ∧ (gpr s 6) = 0x100040350 ∧ (gpr s 2) = 8192 ∧ (gpr s 14) = q.fd ∧ (gpr s 12) = 0x100040350 at inv
    obtain ⟨v0,v7,v6,v2,v14,v12⟩ := inv
    exact .read v0 (.inl v7) v6 v2
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd at inv
    obtain ⟨v0,v7⟩ := inv
    exact .close v0 (.inl v7)
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64 at inv
    obtain ⟨v0,v7⟩ := inv
    exact .close v0 (.inr (.inl v7))
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.rd.signExtend 64 at inv
    obtain ⟨v0,v7⟩ := inv
    exact .close v0 (.inr (.inl v7))
  · rw [k] at inv
    change (gpr s 0) = 25 ∧ (gpr s 7) = 126 at inv
    obtain ⟨v0,v7⟩ := inv
    exact .exit v0 (.inl v7)
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.wr.setWidth 64 at inv
    obtain ⟨v0,v7⟩ := inv
    exact .close v0 (.inr (.inr (v7.trans fresh.2.2.2.2.2.symm)))
  · rw [k] at inv
    change (gpr s 0) = 23 ∧ (gpr s 7) = 0x10000317f at inv
    obtain ⟨v0,v7⟩ := inv
    exact .exec v0 v7
  · rw [k] at inv
    change (gpr s 0) = 25 ∧ (gpr s 7) = 127 at inv
    obtain ⟨v0,v7⟩ := inv
    exact .exit v0 (.inr v7)
  · rw [k] at inv
    change (gpr s 0) = 4 ∧ PinnedPath (gpr s 7) ∧ (gpr s 6) = 0x241 at inv
    obtain ⟨v0,v7,v6⟩ := inv
    exact .install v0 v7 v6
  · rw [k] at inv
    change (gpr s 0) = 5 ∧ (gpr s 7) = q.fd ∧ PinnedPath (gpr s 14) at inv
    obtain ⟨v0,v7,v14⟩ := inv
    exact .close v0 (.inl v7)
  · rw [k] at inv
    exact .pair inv

end JobChannel.HTTPS.Agent.ToolsEffects
